#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Richard Rex McKnight
"""Unconditional Pratt-Lucas primality certificate for secp256k1 n and n - 1."""

import math
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
P57, P68 = 107361793816595537, 174723607534414371449
P109, Q95 = 341948486974166000522343609283189, 29047611873442575647497758179
ok = {2, 3, 17, 59, 109, 149, 293, 631, 4051, 16699, 85831, 120233, 305873, 4681609, 44706919, 545358713, 297159362677}
assert all(q == 2 or (q > 2 and q % 2 and all(q % d for d in range(3, math.isqrt(q) + 1, 2))) for q in ok)
def lucas(N, facs, a):
    assert N > 2 and math.prod(q**e for q, e in facs) == N - 1 and pow(a, N - 1, N) == 1
    assert all(e >= 1 and q in ok and pow(a, (N - 1) // q, N) != 1 for q, e in facs)
    ok.add(N)
lucas(Q95,  [(2,1), (293,1), (305873,1), (545358713,1), (297159362677,1)], 2)
lucas(P57,  [(2,4), (16699,1), (85831,1), (4681609,1)], 3)
lucas(P68,  [(2,3), (17,1), (59,1), (4051,1), (120233,1), (44706919,1)], 3)
lucas(P109, [(2,2), (3,3), (109,1), (Q95,1)], 2)
lucas(n,    [(2,6), (3,1), (149,1), (631,1), (P57,1), (P68,1), (P109,1)], 7)
print("Verified: unconditional Pratt-Lucas proof for n and all 7 factors of n-1.")
