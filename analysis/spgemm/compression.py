"""Screening for research/06: how many scalar products per output nonzero does A*A need?

For every matrix directory DIR/NAME/NAME.mtx (Matrix Market, pattern only, values set to 1) prints
flops = sum_k nnz(A[:,k]) * nnz(A[k,:]), nnz(A*A), their ratio (compression factor) and two
operation-count ratios against flops:
  sketch_over_flops: Pagh's exact recovery, 2 FFTs of length nnz(C) per active middle index
  dense_over_flops : hashing rows and columns to b1 x b2 = nnz(C) buckets, dense product
Usage: python3 analysis/spgemm/compression.py DIR > bench/results/spgemm_ratio_vm.csv
"""
import sys, time, glob, os
import numpy as np, scipy.io, scipy.sparse as sp
print("name,n,nnz,active_k,flops,nnz_C,cf,max_k_dd,sketch_over_flops,dense_over_flops,spgemm_s,ns_per_flop")
for d in sorted(glob.glob(os.path.join(sys.argv[1], "*"))):
    name = os.path.basename(d)
    A = sp.csr_matrix(scipy.io.mmread(os.path.join(d, name + ".mtx")))
    A.data[:] = 1.0
    n = A.shape[0]
    col = np.diff(A.tocsc().indptr).astype(np.int64)  # nnz of column k of A
    row = np.diff(A.indptr).astype(np.int64)          # nnz of row k of A
    dd = col * row
    flops = int(dd.sum()); active = int((dd > 0).sum())
    if flops > 4e9:
        print(f"{name},{n},{A.nnz},{active},{flops},skipped"); continue
    t = time.perf_counter(); C = A @ A; t = time.perf_counter() - t
    b = C.nnz
    # Pagh exact recovery: 2 forward FFTs of length >= b per active middle index
    sketch = 2 * active * b * np.log2(max(b, 2))
    # compress rows and columns to b1 x b2 with b1*b2 = b, dense product b1 * active * b2
    dense = active * b
    print(f"{name},{n},{A.nnz},{active},{flops},{b},{flops/b:.2f},{int(dd.max())},"
          f"{sketch/flops:.0f},{dense/flops:.0f},{t:.3f},{1e9*t/flops:.2f}", flush=True)
