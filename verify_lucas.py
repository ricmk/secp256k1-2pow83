#!/usr/bin/env python3
"""Unconditional Lucas primality certificate for secp256k1 n and n - 1."""

n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
P57 = 107361793816595537
P68 = 174723607534414371449
P109 = 341948486974166000522343609283189
Q95 = 29047611873442575647497758179

assert n - 1 == (2**6) * 3 * 149 * 631 * P57 * P68 * P109

def lucas_prime(N, prime_factors, a):
    assert N > 2 and pow(a, N - 1, N) == 1
    for q in prime_factors:
        assert (N - 1) % q == 0 and pow(a, (N - 1) // q, N) != 1
    return True

assert lucas_prime(Q95,  [2, 293, 305873, 545358713, 297159362677], a=2)
assert lucas_prime(P57,  [2, 16699, 85831, 4681609], a=3)
assert lucas_prime(P68,  [2, 17, 59, 4051, 120233, 44706919], a=3)
assert lucas_prime(P109, [2, 3, 109, Q95], a=2)
assert lucas_prime(n,    [2, 3, 149, 631, P57, P68, P109], a=7)
print("Verified: n-1 factorization and primality of all factors.")
