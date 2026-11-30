"""Cost model: best recursion plan mixing classical GEMM, Strassen-Winograd and a <9,10,11;640>
level, in units of one GEMM flop. k is the cost of one element addition relative to a GEMM flop,
A640 the addition count of the 640 scheme. Prints the cost relative to classical and the plan
(S = Strassen-Winograd level, F = 640 level, G = GEMM)."""
from functools import lru_cache

S640 = 990 ** (1 / 3)


def best(n, k, a640, minb=256):
    @lru_cache(None)
    def c(n):
        opts = [(2 * n**3, 'G')]
        if n / 2 >= minb:
            x, p = c(n / 2)
            opts.append((7 * x + 15 * k * (n / 2) ** 2, 'S' + p))
        if n / S640 >= minb:
            x, p = c(n / S640)
            opts.append((640 * x + a640 * k * (n / S640) ** 2, 'F' + p))
        return min(opts)
    return c(n)


if __name__ == '__main__':
    for k in (2, 10, 30):
        for a in (6848, 4000, 2300):
            row = [f'{n}:{best(n, k, a)[0] / (2 * n**3):.3f}/{best(n, k, a)[1]}'
                   for n in (2048, 4096, 8192, 16384, 32768)]
            print(f'k={k:2d} A640={a:5d}', '  '.join(row))
