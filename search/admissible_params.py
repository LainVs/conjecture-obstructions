# -*- coding: utf-8 -*-
"""Corrected admissible parameter list, and the gamma <= 2 case.

SRG(v,k,1,2) has  lambda-mu = -1,  d = sqrt(4k-7),  and multiplicities
    f,g = (1/2) [ (v-1) -/+ (2k + (v-1)(lambda-mu)) / d ].
So two integrality conditions, not one:
    (I1)  4k - 7 = d^2   with d odd
    (I2)  (2k - (v-1)) / d  is an integer
Together with v = 1 + k + k(k-2)/2 these give a finite list.
"""
from __future__ import annotations

import sys
from fractions import Fraction


def admissible(limit=10 ** 7):
    out = []
    d = 1
    while True:
        if d * d % 4 != 1:
            d += 2
            continue
        k = (d * d + 7) // 4
        v = 1 + k + k * (k - 2) // 2
        if v > limit:
            break
        # (I2): multiplicities
        num = 2 * k - (v - 1)          # (lambda-mu) = -1
        if num % d == 0:
            f = Fraction(v - 1 + num // d, 2)
            g = Fraction(v - 1 - num // d, 2)
            if f.denominator == 1 and g.denominator == 1:
                out.append((v, k, d, int(f), int(g)))
        d += 2
    return out


def main() -> int:
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

    print("All SRG(v,k,1,2) satisfying BOTH integrality conditions, v <= 10^7")
    print()
    print("  %-8s %-5s %-4s %-7s %-7s %s" % ("v", "k", "d", "f", "g", "status"))
    print("  " + "-" * 66)
    known = {
        3: "SRG exists (K3)",
        9: "SRG exists (Paley(9) = 3x3 rook)",
        99: "OPEN - Conway's 99-graph, $1000",
        243: "SRG exists (Berlekamp-van Lint-Seidel)",
        6273: "OPEN (Conway family)",
        494019: "OPEN (Conway family)",
    }
    for v, k, d, f, g in admissible(10 ** 7):
        print("  %-8d %-5d %-4d %-7d %-7d %s"
              % (v, k, d, f, g, known.get(v, "")))
    print()
    print("Excluded by integrality (would pass only 4k-7 = d^2):")
    for d in (5, 11, 13, 15, 17, 19):
        k = (d * d + 7) // 4
        if 4 * k - 7 != d * d:
            continue
        v = 1 + k + k * (k - 2) // 2
        num = 2 * k - (v - 1)
        if num % d != 0:
            print("    v=%-5d k=%-4d d=%-3d   (2k-(v-1))/d = %s  not an integer"
                  % (v, k, d, Fraction(num, d)))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
