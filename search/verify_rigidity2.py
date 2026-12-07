# -*- coding: utf-8 -*-
"""Corrected verification of the rigidity theorem, plus the v=99 decision.

HYPOTHESES used by the theorem (NOT "lambda_max <= 1" alone):
    H abelian Cayley, connected
    (i)   lambda(H) <= 1        every edge has at most 1 common neighbour
    (ii)  mu(H)     <= 2        every non-edge has at most 2 common neighbours
    (iii) gamma(complement H) >= 3

Under (iii), every pair of vertices of H has a common neighbour (Lemma A),
so (i) upgrades to "every edge has EXACTLY 1 common neighbour".  That is the
hypothesis the doubling argument needs.  With 2S = S, a non-edge pair (0,x) has
an involution w -> x-w without fixed points, so its common-neighbour count is
even; (ii) then forces it to be exactly 2.

Conclusion: H is SRG(v,k,1,2).

Consequence for the search: a counterexample whose complement is an abelian
Cayley graph must have H = SRG(v,k,1,2).  Integrality of the eigenvalues gives
4k-7 = d^2, hence v = 1 + k + k(k-2)/2 with k = (d^2+7)/4, d odd:
    v = 3, 9, 33, 99, 243, 513, ...
"""
from __future__ import annotations

import itertools
import sys
import time

import networkx as nx

sys.path.insert(0, r"C:\Users\Lenovo\Desktop\one_project\search")
import gt_search as s  # noqa: E402
from verify_rigidity import (  # noqa: E402
    small_abelian_groups, connection_sets, cayley, neg,
)


def closed_common(H, u, v):
    return len(set(H[u]) & set(H[v]))


def every_pair_shares_neighbour(H) -> bool:
    nodes = list(H.nodes())
    for i, u in enumerate(nodes):
        Nu = set(H[u])
        for v in nodes[i + 1:]:
            if not (Nu & set(H[v])):
                return False
    return True


def srg_check(H):
    """Return (is_srg_1_2, v, k, note)."""
    degs = {d for _, d in H.degree()}
    if len(degs) != 1:
        return False, H.number_of_nodes(), None, "not regular: %s" % sorted(degs)
    k = degs.pop()
    nodes = list(H.nodes())
    for i, u in enumerate(nodes):
        Nu = set(H[u])
        for v in nodes[i + 1:]:
            c = len(Nu & set(H[v]))
            if H.has_edge(u, v):
                if c != 1:
                    return False, len(nodes), k, "edge with %d common" % c
            else:
                if c != 2:
                    return False, len(nodes), k, "non-edge with %d common" % c
    return True, len(nodes), k, "SRG(%d,%d,1,2)" % (len(nodes), k)


def part1_rigidity(limit=26):
    """Every instance satisfying (i),(ii),(iii) must be SRG(v,k,1,2)."""
    tested = 0
    failures = []
    seen = set()
    for gname, elems, add, zero in small_abelian_groups(limit):
        for S in connection_sets(elems, add, zero):
            H = cayley(elems, add, zero, S)
            if not nx.is_connected(H):
                continue
            # (iii) via Lemma A: every pair shares a neighbour
            if not every_pair_shares_neighbour(H):
                continue
            # (i) lambda <= 1 and (ii) mu <= 2
            lam = 0
            mu = 0
            nodes = list(H.nodes())
            ok = True
            for i, u in enumerate(nodes):
                Nu = set(H[u])
                for v in nodes[i + 1:]:
                    c = len(Nu & set(H[v]))
                    if H.has_edge(u, v):
                        lam = max(lam, c)
                    else:
                        mu = max(mu, c)
                if lam > 1 or mu > 2:
                    ok = False
                    break
            if not ok:
                continue
            tested += 1
            good, v, k, note = srg_check(H)
            key = (v, k, good)
            if key not in seen:
                seen.add(key)
                print("    (v=%d k=%s) %s  group=%s" % (v, k, note, gname), flush=True)
            if not good:
                failures.append((gname, S, v, k, note))
    return tested, failures


def doubling_orbits(elems, add, zero):
    """Orbits of x -> 2x on a finite abelian group."""
    seen = set()
    orbits = []
    for e in elems:
        if e in seen:
            continue
        orb = []
        x = e
        while x not in seen:
            seen.add(x)
            orb.append(x)
            x = add(x, x)
        orbits.append(orb)
    return orbits


def part2_v99():
    """All abelian Cayley SRG(99,14,1,2), using 2S = S to cut the search."""
    target_v, target_k = 99, 14
    found = []
    for gname, elems, add, zero in small_abelian_groups(target_v):
        if len(elems) != target_v:
            continue
        orbits = doubling_orbits(elems, add, zero)
        nz_orbits = [o for o in orbits if zero not in o]
        # S must be a union of doubling orbits, symmetric, size 14, 0 not in S
        for r in range(1, len(nz_orbits) + 1):
            for combo in itertools.combinations(nz_orbits, r):
                S = set()
                for o in combo:
                    S.update(o)
                if len(S) != target_k:
                    continue
                if not all(neg(add, zero, x, elems) in S for x in S):
                    continue
                H = cayley(elems, add, zero, S)
                if not nx.is_connected(H):
                    continue
                good, v, k, note = srg_check(H)
                if good:
                    found.append((gname, tuple(sorted(S, key=str))))
    return found


def main() -> int:
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

    t0 = time.time()
    print("=" * 72)
    print("PART 1  rigidity:  (lambda<=1) & (mu<=2) & every pair shares a nbr")
    print("                   ==>  H is SRG(v,k,1,2)")
    tested, failures = part1_rigidity(26)
    print("  instances satisfying all hypotheses : %d" % tested)
    print("  violations of the conclusion        : %d" % len(failures))
    for f in failures[:10]:
        print("    FAIL", f)
    print("  %.1fs" % (time.time() - t0))
    print()
    print("=" * 72)
    print("PART 2  v = 99: does SRG(99,14,1,2) exist as an abelian Cayley graph?")
    t1 = time.time()
    found = part2_v99()
    print("  realisations found : %d   (%.1fs)" % (len(found), time.time() - t1))
    for gname, S in found[:5]:
        print("    group %-12s S=%s" % (gname, S))
    print()
    print("  NOTE: this only rules out ABELIAN CAYLEY realisations.")
    print("        A non-Cayley SRG(99,14,1,2) could still exist.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
