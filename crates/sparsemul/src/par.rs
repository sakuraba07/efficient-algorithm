//! Thin layer over a persistent thread pool (rayon) with the shape of `std::thread::scope`.
//!
//! Starting OS threads for every parallel step costs a few hundred microseconds per step, which
//! dominates on small inputs; pool workers are reused instead. Tasks spawned in a [`scope`] are
//! only collected at first; they all run, in parallel, at the first `join` (or at the end of the
//! scope), so code written as "spawn everything, then join everything" keeps its meaning.
use rayon::prelude::*;
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::sync::{Arc, Mutex, OnceLock};

thread_local! {
    /// Set while running under `with_threads(1, ..)`: tasks then run one after another.
    static SEQUENTIAL: Cell<bool> = const { Cell::new(false) };
}

type Task<'env, T> = Box<dyn FnOnce() -> T + Send + 'env>;

pub struct Scope<'env, T> {
    pending: RefCell<Vec<Task<'env, T>>>,
    results: RefCell<Vec<Option<T>>>,
}

pub struct Handle<'scope, 'env, T> {
    scope: &'scope Scope<'env, T>,
    index: usize,
}

impl<'env, T: Send> Scope<'env, T> {
    pub fn spawn<'scope>(
        &'scope self,
        task: impl FnOnce() -> T + Send + 'env,
    ) -> Handle<'scope, 'env, T> {
        let mut pending = self.pending.borrow_mut();
        let index = self.results.borrow().len() + pending.len();
        pending.push(Box::new(task));
        Handle { scope: self, index }
    }

    fn run_pending(&self) {
        let tasks = std::mem::take(&mut *self.pending.borrow_mut());
        let done: Vec<T> = if tasks.len() <= 1 || SEQUENTIAL.with(|s| s.get()) {
            tasks.into_iter().map(|task| task()).collect()
        } else {
            tasks
                .into_par_iter()
                .with_max_len(1)
                .map(|task| task())
                .collect()
        };
        self.results.borrow_mut().extend(done.into_iter().map(Some));
    }
}

impl<T: Send> Handle<'_, '_, T> {
    /// Result of the task (running all pending tasks of the scope first). Always `Ok`: a
    /// panicking task propagates the panic instead.
    pub fn join(self) -> std::thread::Result<T> {
        if self.scope.results.borrow().len() <= self.index {
            self.scope.run_pending();
        }
        let value = self.scope.results.borrow_mut()[self.index].take();
        Ok(value.expect("task result taken twice"))
    }
}

/// Runs `f`, then every task it spawned and did not join.
pub fn scope<'env, T: Send, R>(f: impl FnOnce(&Scope<'env, T>) -> R) -> R {
    let scope = Scope {
        pending: RefCell::new(Vec::new()),
        results: RefCell::new(Vec::new()),
    };
    let out = f(&scope);
    scope.run_pending();
    out
}

/// Runs `f` with parallel steps limited to `threads` threads (a pool per thread count is created
/// on first use and kept).
pub fn with_threads<R: Send>(threads: usize, f: impl FnOnce() -> R + Send) -> R {
    if threads <= 1 {
        let before = SEQUENTIAL.with(|s| s.replace(true));
        let out = f();
        SEQUENTIAL.with(|s| s.set(before));
        return out;
    }
    static POOLS: OnceLock<Mutex<HashMap<usize, Arc<rayon::ThreadPool>>>> = OnceLock::new();
    let pool = {
        let mut pools = POOLS.get_or_init(Default::default).lock().unwrap();
        pools
            .entry(threads)
            .or_insert_with(|| {
                let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build();
                Arc::new(pool.expect("cannot start the thread pool"))
            })
            .clone()
    };
    pool.install(f)
}
