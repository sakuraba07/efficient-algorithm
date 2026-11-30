"""Sparsity, coefficient and stability statistics of a matrix multiplication scheme.

Reads the Data.lean of arhancanli/quantavane-fmm-9x10x11 (Palomar PALOMAR-2026-11-14-000005,
commit f4e076c0). Usage: scheme_stats.py PATH/TO/Data.lean OUT.npz
"""
import collections
import re
import sys

import numpy as np

src = __import__('pathlib').Path(sys.argv[1]).read_text()
dU, dV, dW = (int(re.search(rf'def {n} : Nat := (\d+)', src).group(1)) for n in ('dU','dV','dW'))
N, M, P = 9, 10, 11
terms = []
for m in re.finditer(r'Term\.mk\s*((?:\[[^\]]*\]\s*){6})', src):
    lists = re.findall(r'\[([^\]]*)\]', m.group(1))
    pairs = [[(int(a), int(b)) for a, b in re.findall(r'\((\d+), (\d+)\)', l)] for l in lists]
    terms.append(pairs)
R = len(terms)
U = np.zeros((R, N*M)); V = np.zeros((R, M*P)); W = np.zeros((R, N*P))
for i, (up, un, vp, vn, wp, wn) in enumerate(terms):
    for k, c in up: U[i, k] += c / dU
    for k, c in un: U[i, k] -= c / dU
    for k, c in vp: V[i, k] += c / dV
    for k, c in vn: V[i, k] -= c / dV
    for k, c in wp: W[i, k] += c / dW
    for k, c in wn: W[i, k] -= c / dW
# numeric check of A*B
rng = np.random.default_rng(0)
A = rng.standard_normal((N, M)); B = rng.standard_normal((M, P))
m = (U @ A.ravel()) * (V @ B.ravel())
C = (W.T @ m).reshape(N, P)
print('R =', R, 'dU,dV,dW =', dU, dV, dW)
print('max |C - AB| =', np.abs(C - A @ B).max())
for name, X in (('U', U), ('V', V), ('W', W)):
    nz = X[X != 0]
    vals = collections.Counter(np.abs(nz).round(10))
    print(f'{name}: nnz={len(nz)}  per-term mean={len(nz)/R:.1f} max={int((X!=0).sum(1).max())}  '
          f'max|c|={np.abs(nz).max():.4g} min|c|={np.abs(nz).min():.4g}  '
          f'frac(|c|==1)={vals[1.0]/len(nz):.3f}  distinct|c|={len(vals)}')
nU, nV, nW = (int((X != 0).sum()) for X in (U, V, W))
adds = (nU - R) + (nV - R) + (nW - N*P)
print('block additions (naive, no CSE):', adds, ' vs classical block mults saved:', N*M*P - R)
# stability proxy (Bini-Lotti / Ballard et al.): e = max over output of sum_i |u_i|_1 |v_i|_1 |w_i|
print('growth proxy max_j sum_i ||u_i||1 ||v_i||1 |w_ij| =',
      (np.abs(U).sum(1)[:,None]*np.abs(V).sum(1)[:,None]*np.abs(W)).sum(0).max(), '(classical: 10)')
np.savez(sys.argv[2], U=U, V=V, W=W)
