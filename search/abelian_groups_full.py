# -*- coding: utf-8 -*-
"""Complete enumeration of abelian groups of a given order, then decide
whether SRG(99,14,1,2) has an abelian Cayley realisation.

The earlier script generated only products of a small fixed list of cyclic
groups, which MISSES Z3 x Z3 x Z11 (order 99).  This file fixes that by
factoring the order and taking all partitions of the prime-power exponents.

Abelian groups of order n = prod p^e are exactly prod_i Z(p^(e_i)) over
partitions e = e_1 + ... + e_k.
"""
from __future__ import annotations

import itertools
import sys

import networkx as nx


# ------------------------------------------------------- group construction

def factorize(n: int) -> dict[int, int]:
    out = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def partitions(n: int):
    """All partitions of n as non-increasing tuples."""
    if n == 0:
        yield ()
        return
    def helper(remaining, maxpart):
        if remaining == 0:
            yield ()
            return
        for first in range(min(remaining, maxpart), 0, -1):
            for rest in helper(remaining - first, first):
                yield (first,) + rest
    yield from helper(n, n)


def abelian_groups_of_order(n: int):
    """Every abelian group of order n, as (name, elements, add, zero)."""
    fac = factorize(n)
    # for each prime power p^e, choose a partition of e -> cyclic factors p^(e_i)
    per_prime = []
    for p, e in fac.items():
        opts = []
        for part in partitions(e):
            name = "x".join("Z%d" % (p ** ei) for ei in part)
            mods = [p ** ei for ei in part]
            opts.append((name, mods))
        per_prime.append(opts)

    out = []
    for combo in itertools.product(*per_prime):
        name = " x ".join(c[0] for c in combo)
        mods = []
        for _, ms in combo:
            mods.extend(ms)
        elems = list(itertools.product(*[range(m) for m in mods])) if mods else [()]
        def add(a, b, mods=tuple(mods)):
            return tuple((x + y) % m for x, y, m in zip(a, b, mods))
        zero = tuple(0 for _ in mods)
        out.append((name, elems, add, zero))
    return out


# -------------------------------------------------------------- graph tools

def cayley(elems, add, zero, S):
    idx = {e: i for i, e in enumerate(elems)}
    G = nx.Graph()
    G.add_nodes_from(range(len(elems)))
    for i, x in enumerate(elems):
        for s in S:
            G.add_edge(i, idx[add(x, s)])
    return G


def neg_of(elems, add, zero, x):
    for y in elems:
        if add(x, y) == zero:
            return y
    raise RuntimeError("no inverse")


def doubling_orbits(elems, add, zero):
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


def is_srg_1_2(H, k):
    if set(d for _, d in H.degree()) != {k}:
        return False
    nodes = list(H.nodes())
    for i, u in enumerate(nodes):
        Nu = set(H[u])
        for v in nodes[i + 1:]:
            c = len(Nu & set(H[v]))
            if H.has_edge(u, v):
                if c != 1:
                    return False
            else:
                if c != 2:
                    return False
    return True


def search_abelian_cayley_srg(v: int, k: int):
    """All abelian Cayley graphs on groups of order v that are SRG(v,k,1,2)."""
    found = []
    tried = 0
    for gname, elems, add, zero in abelian_groups_of_order(v):
        orbits = doubling_orbits(elems, add, zero)
        nz = [o for o in orbits if zero not in o]
        # S is a union of doubling orbits (2S = S), symmetric, size k
        for r in range(1, len(nz) + 1):
            for combo in itertools.combinations(nz, r):
                S = set()
                for o in combo:
                    S.update(o)
                if len(S) != k:
                    continue
                if not all(neg_of(elems, add, zero, x) in S for x in S):
                    continue
                tried += 1
                H = cayley(elems, add, zero, S)
                if not nx.is_connected(H):
                    continue
                if is_srg_1_2(H, k):
                    found.append((gname, tuple(sorted(S, key=str))))
    return found, tried


def main() -> int:
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

    print("Abelian groups of order 99:")
    for gname, elems, add, zero in abelian_groups_of_order(99):
        print("  %-20s size=%d" % (gname, len(elems)))
    print()

    for v, k in ((9, 4), (33, 8), (99, 14)):
        print("=" * 64)
        print("v=%d  k=%d" % (v, k))
        print("  abelian groups of this order:", len(abelian_groups_of_order(v)))
        found, tried = search_abelian_cayley_srg(v, k)
        print("  candidate connection sets tried (2S=S, |S|=k): %d" % tried)
        print("  SRG(%d,%d,1,2) realisations found: %d" % (v, k, len(found)))
        for gname, S in found[:6]:
            print("      %-22s |S|=%d" % (gname, len(S)))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
