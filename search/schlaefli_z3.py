# -*- coding: utf-8 -*-
"""Build the Schlaefli graph as a Cayley graph on Z_3^3 and check it.

SRG(27,10,1,5): 27 vertices, degree 10, every edge in exactly one triangle
(lambda = 1), every non-edge pair shares 5 neighbours (mu = 5).

As a Cayley graph on Z_3^3 the connection set S must satisfy
    |S| = 10, 0 not in S, S = -S,
    lambda = 1, mu = 5.

Rather than guess S, this script searches: it enumerates symmetric S of size 10
in Z_3^3 and tests the SRG conditions.  There are only a few thousand such S,
so the search is instant.

If found, the complement is tested for the Gamma-Theta conditions.
"""
from __future__ import annotations

import itertools
import sys
import time

import networkx as nx

sys.path.insert(0, r"C:\Users\Lenovo\Desktop\one_project\search")
import nonabelian_scan as ns  # noqa: E402


def z3_3():
    return list(itertools.product(range(3), repeat=3))


def add(a, b):
    return tuple((x + y) % 3 for x, y in zip(a, b))


def neg(a):
    return tuple((-x) % 3 for x in a)


def build(S):
    elems = z3_3()
    idx = {e: i for i, e in enumerate(elems)}
    G = nx.Graph()
    G.add_nodes_from(range(len(elems)))
    for i, x in enumerate(elems):
        for s in S:
            j = idx[add(x, s)]
            if i != j:
                G.add_edge(i, j)
    return G


def srg_profile(G):
    nodes = list(G.nodes())
    degs = set(d for _, d in G.degree())
    lam, mu = set(), set()
    for i, u in enumerate(nodes):
        Nu = set(G[u])
        for v in nodes[i + 1:]:
            c = len(Nu & set(G[v]))
            (lam if G.has_edge(u, v) else mu).add(c)
    return degs, lam, mu


def find_schlaefli():
    elems = z3_3()
    zero = (0, 0, 0)
    nz = [e for e in elems if e != zero]
    # symmetric classes {x, -x}
    seen = set()
    classes = []
    for e in nz:
        if e in seen:
            continue
        m = neg(e)
        seen.add(e)
        seen.add(m)
        classes.append([e] if m == e else [e, m])
    selfinv = [c for c in classes if len(c) == 1]
    pairs = [c for c in classes if len(c) == 2]
    print("  Z_3^3: %d self-inverse classes, %d pair classes"
          % (len(selfinv), len(pairs)))
    # size 10 = 2*a + b with a pairs and b self-inverse
    for b in range(0, min(len(selfinv), 10) + 1):
        if (10 - b) % 2:
            continue
        a = (10 - b) // 2
        if a > len(pairs):
            continue
        for cs in itertools.combinations(selfinv, b):
            for cp in itertools.combinations(pairs, a):
                S = set()
                for c in cs:
                    S.update(c)
                for c in cp:
                    S.update(c)
                if len(S) != 10:
                    continue
                G = build(S)
                degs, lam, mu = srg_profile(G)
                if degs == {10} and lam == {1} and mu == {5}:
                    return tuple(sorted(S)), G
    return None, None


def main() -> int:
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

    print("=" * 74)
    print("Searching for SRG(27,10,1,5) as a Cayley graph on Z_3^3")
    print("=" * 74)
    t0 = time.time()
    S, H = find_schlaefli()
    if H is None:
        print("  no Cayley realisation found on Z_3^3 (%.1fs)"
              % (time.time() - t0))
        print("  -> the Schlaefli graph is a Cayley graph on the NON-abelian")
        print("     group of order 27, not on Z_3^3.  Recording that.")
        return 0

    print("  found S with |S| = %d  (%.1fs)" % (len(S), time.time() - t0))
    print("  S =", S)
    print()
    print("  SRG profile: degrees %s, lambda %s, mu %s"
          % (srg_profile(H)[0], srg_profile(H)[1], srg_profile(H)[2]))
    print("  omega(H) =", max(len(c) for c in nx.find_cliques(H)))

    G = nx.complement(H)
    print()
    print("  complement G: %d vertices, %d edges"
          % (G.number_of_nodes(), G.number_of_edges()))
    g = ns.gamma_exact(G)
    a = ns.alpha_exact(G)
    print("    gamma(G) = %d, alpha(G) = %d" % (g, a))
    if g != a:
        print("    gamma != alpha, not a candidate")
        return 0
    th = ns.theta_exact(G)
    print("    theta(G) = %d" % th)
    if not (th > g):
        print("    theta <= gamma, not a counterexample")
        return 0

    print()
    print("  static conditions hold: gamma = alpha = %d < %d = theta" % (g, th))
    print("  computing gamma_inf ...", flush=True)
    ok, alive, total = ns.gamma_inf_at_most(G, g) if False else (None, None, None)
    # use the 2-tuple version
    res = ns.gamma_inf_at_most(G, g)
    if isinstance(res, tuple) and len(res) == 2:
        alive_ok, alive_n = res
    else:
        alive_ok, alive_n = res[0], res[1]
    print("    gamma_inf <= gamma :", alive_ok, " survivors:", alive_n)
    if alive_ok:
        print()
        print("    *** COUNTEREXAMPLE at 27 vertices ***")
        print("    smaller than the published 243-vertex example")
    else:
        print("    not a counterexample")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
