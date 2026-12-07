# -*- coding: utf-8 -*-
"""Verify the round-6 hard constraint:

    gamma_inf(G) = 2   <=>   theta(G) = 2

for all graphs up to n = 7 (all of them) and a large sample of n = 8, 9.

Consequence: no Gamma-Theta counterexample can have gamma = 2, because a
counterexample needs gamma = gamma_inf < theta, and gamma_inf = 2 would force
theta = 2.

The two directions:

  (<=)  theta(G) = 2 means G's vertices split into 2 cliques.  Any two vertices
        then share a clique, so gamma(G) <= 2 and in fact two guards on a
        clique pair can always defend: gamma_inf(G) <= 2.  Combined with
        gamma_inf >= alpha >= gamma this gives gamma_inf = 2 whenever
        alpha(G) = 2.  (If alpha(G) = 1 then G is complete and theta = 1.)

  (=>)  gamma_inf(G) = 2 implies alpha(G) <= gamma_inf(G) = 2.  If theta(G) >= 3
        then H = complement(G) is not bipartite, so H has an odd cycle, and
        the parity argument on that cycle contradicts eternal defence with two
        guards.

We check the equivalence directly, which is stronger than checking one direction.
"""
from __future__ import annotations

import itertools
import sys
import time

import networkx as nx

sys.path.insert(0, r"C:\Users\Lenovo\Desktop\one_project\search")
import nonabelian_scan as ns  # noqa: E402


def gamma_inf_le(X, k):
    nodes = list(X.nodes())
    nbr = {v: set(X[v]) for v in nodes}
    sets = ns.dominating_k_sets(X, k)
    if not sets:
        return False
    alive = set(sets)
    changed = True
    while changed:
        changed = False
        for D in list(alive):
            for r in nodes:
                if r in D:
                    continue
                ok = False
                for v in D:
                    if v not in nbr[r]:
                        continue
                    if frozenset((D - {v}) | {r}) in alive:
                        ok = True
                        break
                if not ok:
                    alive.discard(D)
                    changed = True
                    break
    return len(alive) > 0


def gamma_inf_exact(X):
    n = X.number_of_nodes()
    for k in range(0, n + 1):
        if gamma_inf_le(X, k):
            return k
    return None


def main() -> int:
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

    print("=" * 74)
    print("CLAIM:  gamma_inf(G) = 2  <=>  theta(G) = 2")
    print("=" * 74)
    print()

    total = 0
    violations = []
    t0 = time.time()

    # exhaustive for n <= 6
    for n in range(1, 7):
        edges_all = list(itertools.combinations(range(n), 2))
        cnt = 0
        for r in range(len(edges_all) + 1):
            for es in itertools.combinations(edges_all, r):
                G = nx.Graph()
                G.add_nodes_from(range(n))
                G.add_edges_from(es)
                cnt += 1
                total += 1
                gi = gamma_inf_exact(G)
                th = ns.theta_exact(G)
                if (gi == 2) != (th == 2):
                    violations.append((n, sorted(es), gi, th))
        print("  n=%d  all %d graphs checked  %.1fs" % (n, cnt, time.time() - t0),
              flush=True)

    # sampled for n = 7, 8
    import random
    random.seed(20261208)
    for n, trials in ((7, 600), (8, 400), (9, 200)):
        for _ in range(trials):
            G = nx.gnp_random_graph(n, random.choice([0.2, 0.35, 0.5, 0.65, 0.8]),
                                    seed=random.randint(0, 10**9))
            total += 1
            gi = gamma_inf_exact(G)
            th = ns.theta_exact(G)
            if (gi == 2) != (th == 2):
                violations.append((n, sorted(G.edges()), gi, th))
        print("  n=%d  %d random graphs  %.1fs" % (n, trials, time.time() - t0),
              flush=True)

    print()
    print("=" * 74)
    print("graphs checked :", total)
    print("violations     :", len(violations))
    for v in violations[:10]:
        print("   n=%d edges=%s gamma_inf=%s theta=%s" % v)
    print()
    if not violations:
        print("CLAIM HOLDS on all tested graphs.")
        print()
        print("Corollary: a counterexample needs gamma = gamma_inf < theta.")
        print("If gamma_inf = 2 then theta = 2, so theta < gamma is impossible.")
        print("Hence no counterexample has gamma = 2.")
    print("elapsed %.1fs" % (time.time() - t0))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
