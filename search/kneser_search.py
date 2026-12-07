# -*- coding: utf-8 -*-
"""Non-Cayley candidates: Kneser graphs and their complements.

The paper's open question is "find smaller graphs with gamma = gamma_inf < theta".
It does not require the graph to be a Cayley graph.  Round 6 suggested looking
at Kneser graphs and their complements, which the paper itself cites as a source
of high-chromatic graphs.

## Why K(n,3) with n = 9..11 is the right window

For H = K(n,3) (vertices = 3-subsets of [n], edges = disjointness):

  omega(H) = floor(n/3)      -> alpha(complement H) = floor(n/3)
  chi(H)   = n - 6 + 2 = n-4  (Lovasz)   -> theta(complement H) = n-4
  gamma(complement H) = 3 requires every pair of vertices to have a common
      neighbour in H, i.e. for any two triples A, B there is a triple C
      disjoint from both, which needs n >= |A u B| + 3.  Worst case A, B
      disjoint gives |A u B| = 6, so n >= 9.

So n = 9 gives omega = 3 and theta = 5 > 3: the numerical preconditions
gamma = alpha = 3 < theta = 5 hold.  n = 10, 11 give omega = 3 and theta = 6, 7.

This script computes the exact values and, crucially, gamma_inf.
"""
from __future__ import annotations

import itertools
import sys
import time

import networkx as nx

sys.path.insert(0, r"C:\Users\Lenovo\Desktop\one_project\search")
import nonabelian_scan as ns  # noqa: E402


def kneser(n, r):
    """Kneser graph: r-subsets of [n], adjacent iff disjoint."""
    verts = list(itertools.combinations(range(n), r))
    G = nx.Graph()
    G.add_nodes_from(range(len(verts)))
    for i, A in enumerate(verts):
        sA = set(A)
        for j in range(i + 1, len(verts)):
            if sA.isdisjoint(verts[j]):
                G.add_edge(i, j)
    return G, verts


def gamma_inf_le(X, k, verbose=True):
    nodes = list(X.nodes())
    nbr = {v: set(X[v]) for v in nodes}
    sets = ns.dominating_k_sets(X, k)
    if not sets:
        return False, 0, 0
    total = len(sets)
    alive = set(sets)
    rounds = 0
    changed = True
    while changed:
        changed = False
        rounds += 1
        for D in list(alive):
            Dl = list(D)
            for r in nodes:
                if r in D:
                    continue
                ok = False
                for v in Dl:
                    if v not in nbr[r]:
                        continue
                    if frozenset((D - {v}) | {r}) in alive:
                        ok = True
                        break
                if not ok:
                    alive.discard(D)
                    changed = True
                    break
        if verbose:
            print("      round %d: alive %d / %d" % (rounds, len(alive), total),
                  flush=True)
    return len(alive) > 0, len(alive), total


def analyse(n, r):
    t0 = time.time()
    print()
    print("=" * 72)
    print("Kneser K(%d,%d) and its complement" % (n, r))
    print("=" * 72)
    H, verts = kneser(n, r)
    print("  |V| = %d, |E| = %d, regular degree %s"
          % (H.number_of_nodes(), H.number_of_edges(),
             sorted(set(d for _, d in H.degree()))))
    print("  connected:", nx.is_connected(H))
    print("  vertex-transitive by construction (symmetric group on [n])")

    G = nx.complement(H)
    g = ns.gamma_exact(G)
    a = ns.alpha_exact(G)
    t = ns.theta_exact(G)
    wH = max(len(c) for c in nx.find_cliques(H))
    print()
    print("  complement G:")
    print("    gamma(G) = %d" % g)
    print("    alpha(G) = %d   (= omega(Kneser) = %d)" % (a, wH))
    print("    theta(G) = %d" % t)
    ok_static = (g == a) and (t > g)
    print("    static preconditions gamma == alpha < theta :", ok_static)

    if not ok_static:
        print("    -> not a candidate, skipping gamma_inf")
        return None

    print()
    print("  computing gamma_inf(G) at k = %d ..." % g)
    ok, alive, total = gamma_inf_le(G, g)
    print()
    print("    dominating %d-sets : %d" % (g, total))
    print("    eternal survivors  : %d" % alive)
    print("    gamma_inf <= gamma : %s" % ok)
    if ok:
        print()
        print("    *** COUNTEREXAMPLE at %d vertices ***" % G.number_of_nodes())
        return dict(n=G.number_of_nodes(), gamma=g, alpha=a, theta=t,
                    alive=alive, total=total,
                    edges=sorted(tuple(sorted(e)) for e in G.edges()))
    print("    elapsed %.0fs" % (time.time() - t0))
    return None


def main() -> int:
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

    hits = []
    for n in (9, 10, 11):
        r = analyse(n, 3)
        if r:
            hits.append((n, r))

    print()
    print("=" * 72)
    print("COUNTEREXAMPLES FOUND:", len(hits))
    for n, r in hits:
        print("  K(%d,3) complement: n=%d gamma=%d alpha=%d theta=%d "
              "eternal %d/%d"
              % (n, r["n"], r["gamma"], r["alpha"], r["theta"],
                 r["alive"], r["total"]))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
