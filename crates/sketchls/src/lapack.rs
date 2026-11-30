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
