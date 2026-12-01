//! Minimal FFI to the Fortran BLAS/LAPACK interface (column-major, 32-bit integers).
#![allow(clippy::too_many_arguments)]

use std::os::raw::{c_char, c_int};

unsafe extern "C" {
    fn dgeqrf_(
        m: *const c_int,
        n: *const c_int,
        a: *mut f64,
        lda: *const c_int,
        tau: *mut f64,
        work: *mut f64,
        lwork: *const c_int,
        info: *mut c_int,
    );
    fn dgels_(
        trans: *const c_char,
        m: *const c_int,
        n: *const c_int,
        nrhs: *const c_int,
        a: *mut f64,
        lda: *const c_int,
        b: *mut f64,
        ldb: *const c_int,
        work: *mut f64,
        lwork: *const c_int,
        info: *mut c_int,
    );
    fn dgemv_(
        trans: *const c_char,
        m: *const c_int,
        n: *const c_int,
        alpha: *const f64,
        a: *const f64,
        lda: *const c_int,
        x: *const f64,
        incx: *const c_int,
        beta: *const f64,
        y: *mut f64,
        incy: *const c_int,
    );
    fn dgemm_(
        ta: *const c_char,
        tb: *const c_char,
        m: *const c_int,
        n: *const c_int,
        k: *const c_int,
        alpha: *const f64,
        a: *const f64,
        lda: *const c_int,
        b: *const f64,
        ldb: *const c_int,
        beta: *const f64,
        c: *mut f64,
        ldc: *const c_int,
    );
    fn dsyrk_(
        uplo: *const c_char,
        trans: *const c_char,
        n: *const c_int,
        k: *const c_int,
        alpha: *const f64,
        a: *const f64,
        lda: *const c_int,
        beta: *const f64,
        c: *mut f64,
        ldc: *const c_int,
    );
    fn dpotrf_(
        uplo: *const c_char,
        n: *const c_int,
        a: *mut f64,
        lda: *const c_int,
        info: *mut c_int,
    );
    fn dpotrs_(
        uplo: *const c_char,
        n: *const c_int,
        nrhs: *const c_int,
        a: *const f64,
        lda: *const c_int,
        b: *mut f64,
        ldb: *const c_int,
        info: *mut c_int,
    );
    fn dtrsv_(
        uplo: *const c_char,
        trans: *const c_char,
        diag: *const c_char,
        n: *const c_int,
        a: *const f64,
        lda: *const c_int,
        x: *mut f64,
        incx: *const c_int,
    );
}

fn ci(x: usize) -> c_int {
    c_int::try_from(x).expect("dimension exceeds i32")
}

/// QR factorisation in place of the `m x n` column-major matrix `a`; the upper triangle then
/// holds `R`.
pub fn geqrf(m: usize, n: usize, a: &mut [f64]) {
    let (mi, ni) = (ci(m), ci(n));
    let mut tau = vec![0.0; n.min(m)];
    let mut info = 0;
    let mut wq = 0.0;
    let lw = -1;
    unsafe {
        dgeqrf_(
            &mi,
            &ni,
            a.as_mut_ptr(),
            &mi,
            tau.as_mut_ptr(),
            &mut wq,
            &lw,
            &mut info,
        );
        let lw = ci(wq as usize);
        let mut work = vec![0.0; wq as usize];
        dgeqrf_(
            &mi,
            &ni,
            a.as_mut_ptr(),
            &mi,
            tau.as_mut_ptr(),
            work.as_mut_ptr(),
            &lw,
            &mut info,
        );
    }
    assert_eq!(info, 0, "dgeqrf failed");
}

/// Least squares `min ||A x - b||` by Householder QR (`dgels`); `a` is overwritten, the first
/// `n` entries of `b` become `x`.
pub fn gels(m: usize, n: usize, a: &mut [f64], b: &mut [f64]) {
    let (mi, ni, one) = (ci(m), ci(n), 1);
    let t = b'N' as c_char;
    let mut info = 0;
    let mut wq = 0.0;
    let lw = -1;
    unsafe {
        dgels_(
            &t,
            &mi,
            &ni,
            &one,
            a.as_mut_ptr(),
            &mi,
            b.as_mut_ptr(),
            &mi,
            &mut wq,
            &lw,
            &mut info,
        );
        let lw = ci(wq as usize);
        let mut work = vec![0.0; wq as usize];
        dgels_(
            &t,
            &mi,
            &ni,
            &one,
            a.as_mut_ptr(),
            &mi,
            b.as_mut_ptr(),
            &mi,
            work.as_mut_ptr(),
            &lw,
            &mut info,
        );
    }
    assert_eq!(info, 0, "dgels failed");
}

/// `y = alpha op(A) x + beta y` for the `m x n` column-major `a`.
pub fn gemv(
    trans: bool,
    m: usize,
    n: usize,
    alpha: f64,
    a: &[f64],
    x: &[f64],
    beta: f64,
    y: &mut [f64],
) {
    let t = if trans { b'T' } else { b'N' } as c_char;
    let (mi, ni, inc) = (ci(m), ci(n), 1);
    unsafe {
        dgemv_(
            &t,
            &mi,
            &ni,
            &alpha,
            a.as_ptr(),
            &mi,
            x.as_ptr(),
            &inc,
            &beta,
            y.as_mut_ptr(),
            &inc,
        )
    }
}

/// Solve `op(R) x = x` in place, `R` upper triangular `n x n` stored with leading dimension `ld`.
pub fn trsv_upper(trans: bool, n: usize, r: &[f64], ld: usize, x: &mut [f64]) {
    let (u, t, d) = (
        b'U' as c_char,
        if trans { b'T' } else { b'N' } as c_char,
        b'N' as c_char,
    );
    let (ni, ldi, inc) = (ci(n), ci(ld), 1);
    unsafe { dtrsv_(&u, &t, &d, &ni, r.as_ptr(), &ldi, x.as_mut_ptr(), &inc) }
}

/// Normal equations `AᵀA x = Aᵀb` by `dsyrk` + Cholesky (fast; loses accuracy as κ(A)²).
///
/// Returns `Err(k)` when the Cholesky factorization breaks down at the leading minor of order `k`
/// (`dpotrf`'s `info`): for κ(A)² near 1/ε the computed `AᵀA` is no longer positive definite.
/// Whether that happens depends on rounding, hence on the BLAS in use.
pub fn normal_eq(m: usize, n: usize, a: &[f64], b: &[f64]) -> Result<Vec<f64>, i32> {
    let (mi, ni, one) = (ci(m), ci(n), 1);
    let (u, t) = (b'U' as c_char, b'T' as c_char);
    let mut c = vec![0.0; n * n];
    let mut x = vec![0.0; n];
    gemv(true, m, n, 1.0, a, b, 0.0, &mut x);
    let mut info = 0;
    unsafe {
        dsyrk_(
            &u,
            &t,
            &ni,
            &mi,
            &1.0,
            a.as_ptr(),
            &mi,
            &0.0,
            c.as_mut_ptr(),
            &ni,
        );
        dpotrf_(&u, &ni, c.as_mut_ptr(), &ni, &mut info);
        if info != 0 {
            return Err(info);
        }
        dpotrs_(
            &u,
            &ni,
            &one,
            c.as_ptr(),
            &ni,
            x.as_mut_ptr(),
            &ni,
            &mut info,
        );
    }
    assert_eq!(info, 0, "dpotrs failed");
    Ok(x)
}

/// `C = A B` for column-major `A` (`m x k`) and `B` (`k x n`).
pub fn gemm(m: usize, n: usize, k: usize, a: &[f64], b: &[f64]) -> Vec<f64> {
    let (mi, ni, ki) = (ci(m), ci(n), ci(k));
    let nt = b'N' as c_char;
    let mut c = vec![0.0; m * n];
    unsafe {
        dgemm_(
            &nt,
            &nt,
            &mi,
            &ni,
            &ki,
            &1.0,
            a.as_ptr(),
            &mi,
            b.as_ptr(),
            &ki,
            &0.0,
            c.as_mut_ptr(),
            &mi,
        );
    }
    c
}
