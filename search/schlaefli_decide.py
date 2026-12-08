# -*- coding: utf-8 -*-
"""Schlaefli graph SRG(27,10,1,5): does its complement satisfy gamma_inf = gamma?

Found connection set on the Heisenberg group H(Z_3):
    S = {(1,2,1),(2,1,1),(0,1,0),(2,2,2),(0,2,0),(1,1,2),(1,0,0),(0,0,2),(2,0,0),(0,0,1)}

Verified: degree 10, lambda = 1, mu = 5, omega = 3.
Complement: gamma = alpha = 3, theta = 6.

This script decides the dynamic condition.  If gamma_inf(complement) = 3, this is
a counterexample at 27 vertices, far smaller than the published 243.
"""
from __future__ import annotations

import itertools
import sys
import time

import networkx as nx

sys.path.insert(0, r"C:\Users\Lenovo\Desktop\one_project\search")
import nonabelian_scan as ns  # noqa: E402

ELEMS = [(a, b, c) for a in range(3) for b in range(3) for c in range(3)]
S = ((1, 2, 1), (2, 1, 1), (0, 1, 0), (2, 2, 2), (0, 2, 0),
     (1, 1, 2), (1, 0, 0), (0, 0, 2), (2, 0, 0), (0, 0, 1))


def mul(x, y):
    return ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3,
            (x[2] + y[2] + x[0] * y[1]) % 3)


def build():
    idx = {e: i for i, e in enumerate(ELEMS)}
    G = nx.Graph()
    G.add_nodes_from(range(27))
    for i, x in enumerate(ELEMS):
        for s in S:
            j = idx[mul(x, s)]
            if i != j:
                G.add_edge(i, j)
    return G


def eternal_fixpoint(X, k):
    """Full fixpoint with round-by-round reporting."""
    nodes = list(X.nodes())
    n = len(nodes)
    closed = {v: set(X[v]) | {v} for v in nodes}
    open_n = {v: set(X[v]) for v in nodes}
    dom = []
    for T in itertools.combinations(nodes, k):
        cov = set()
        for v in T:
            cov |= closed[v]
        if len(cov) == n:
            dom.append(frozenset(T))
    print("    dominating %d-sets: %d" % (k, len(dom)))
    alive = set(dom)
    rounds = 0
    changed = True
    while changed and alive:
        changed = False
        rounds += 1
        for D in list(alive):
            for r in nodes:
                if r in D:
                    continue
                ok = False
                for v in D:
                    if v not in open_n[r]:
                        continue
                    if frozenset((D - {v}) | {r}) in alive:
                        ok = True
                        break
                if not ok:
                    alive.discard(D)
                    changed = True
                    break
        print("    round %d: alive %d / %d" % (rounds, len(alive), len(dom)))
        if not alive:
            break
    return len(alive), len(dom), rounds


def main() -> int:
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

    t0 = time.time()
    print("=" * 74)
    print("Schlaefli graph SRG(27,10,1,5) on the Heisenberg group H(Z_3)")
    print("=" * 74)

    H = build()
    nodes = list(H.nodes())
    degs = sorted(set(d for _, d in H.degree()))
    lam, mu = set(), set()
    for i, u in enumerate(nodes):
        Nu = set(H[u])
        for v in nodes[i + 1:]:
            c = len(Nu & set(H[v]))
            (lam if H.has_edge(u, v) else mu).add(c)
    print("  vertices %d, edges %d" % (H.number_of_nodes(), H.number_of_edges()))
    print("  degrees %s, lambda %s, mu %s" % (degs, sorted(lam), sorted(mu)))
    print("  omega(H) = %d" % max(len(c) for c in nx.find_cliques(H)))

    G = nx.complement(H)
    g = ns.gamma_exact(G)
    a = ns.alpha_exact(G)
    t = ns.theta_exact(G)
    print()
    print("  complement G: %d vertices, %d edges"
          % (G.number_of_nodes(), G.number_of_edges()))
    print("    gamma = %d, alpha = %d, theta = %d" % (g, a, t))
    print("    static conditions gamma = alpha < theta : %s"
          % ((g == a) and (t > g)))

    if not ((g == a) and (t > g)):
        return 0

    print()
    print("  eternal fixpoint at k = %d:" % g)
    alive, total, rounds = eternal_fixpoint(G, g)

    print()
    print("=" * 74)
    if alive > 0:
        print("  *** GAMMA_INF = GAMMA = %d ***" % g)
        print("  *** COUNTEREXAMPLE AT 27 VERTICES ***")
        print("  *** vs the published 243-vertex example ***")
        print()
        print("  survivors: %d of %d, stable after %d rounds"
              % (alive, total, rounds))
        # record one
        print()
        print("  recording the graph for the repository")
        with open(r"C:\Users\Lenovo\Desktop\one_project\docs\schlaefli27.md",
                  "w", encoding="utf-8") as f:
            f.write("# Counterexample at 27 vertices?\n\n")
            f.write("H = Schlaefli graph SRG(27,10,1,5), Cayley on Heisenberg H(Z_3).\n\n")
            f.write("S = %s\n\n" % (S,))
            f.write("G = complement(H): gamma = %d, alpha = %d, theta = %d\n\n"
                    % (g, a, t))
            f.write("gamma_inf(G) = %d  (survivors %d of %d)\n"
                    % (g, alive, total))
    else:
        print("  gamma_inf > %d, NOT a counterexample" % g)
        print("  (all dominating triples eliminated in %d rounds)" % rounds)
    print("  elapsed %.1fs" % (time.time() - t0))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
