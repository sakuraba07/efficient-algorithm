"""Rabin's irreducibility test for the GF(2^64) modulus used by crates/sketchls (seeded hash).

p(x) = x^64 + x^4 + x^3 + x + 1 is irreducible over GF(2) iff x^(2^64) = x (mod p) and
gcd(x^(2^32) - x, p) = 1 (64 has the single prime divisor 2).
"""
P = (1 << 64) | 0b11011


def mulmod(a, b, p=P):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a >> 64:
            a ^= p
    return r


def frob(k):
    """x^(2^k) mod p."""
    t = 2
    for _ in range(k):
        t = mulmod(t, t)
    return t


def pgcd(a, b):
    while b:
        while a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length() - b.bit_length())
        a, b = b, a
    return a


if __name__ == '__main__':
    assert frob(64) == 2, 'x^(2^64) != x'
    assert pgcd(P, frob(32) ^ 2) == 1, 'common factor with x^(2^32) - x'
    print('x^64 + x^4 + x^3 + x + 1 is irreducible over GF(2)')
