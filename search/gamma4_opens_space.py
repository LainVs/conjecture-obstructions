# -*- coding: utf-8 -*-
"""Test the round-5 claim: gamma >= 4 is much less constrained than gamma = 3.

The reasoning given was:
  gamma = 3  forces  every pair of vertices to share a neighbour  (Lemma A),
  gamma >= 4 only forces  every TRIPLE to share a common neighbour,
  which is a far weaker requirement and no longer forces lambda = 1.

This script measures how many graphs survive each stage, as a function of the
target gamma.  For each graph we compute gamma exactly and check whether the
"all k-subsets share a common neighbour" condition holds for k = gamma - 1.

By Lemma A generalised: gamma(G) >= m  <=>  every (m-1)-subset of V(H) has an
empty common neighbourhood in H.  (For m-1 = 2 this is the pair condition.)
"""
from __future__ import annotations

import itertools
import sys
import time

import networkx as nx

sys.path.insert(0, r"C:\Users\Lenovo\Desktop\one_project\search")
import nonabelian_scan as ns  # noqa: E402


def common_nbrs(G, S):
    """Vertices adjacent to every element of S."""
    if not S:
        return set(G.nodes())
    out = set(G[S[0]])
    for v in S[1:]:
        out &= set(G[v])
    return out


def gamma_ge_m(G, m):
    """gamma(G) >= m  <=>  no (m-1)-subset dominates G.

    Equivalently, every (m-1)-subset of V(complement) has a common neighbour
    in complement.
    """
    H = nx.complement(G)
    nodes = list(H.nodes())
    if m <= 1:
        return True
    for S in itertools.combinations(nodes, m - 1):
        if not common_nbrs(H, S):
            return False
    return True


def main() -> int:
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

    print("=" * 74)
    print("How rare is each constraint?  Cayley graphs of non-abelian groups")
    print("=" * 74)
    print()
    print("%-9s %5s %8s %8s %8s %8s" %
          ("group", "n", "total", "lam<=1", "gamma>=3", "gamma>=4"))
    print("-" * 60)

    for g in ns.groups_of_order_small():
        if g.is_abelian():
            continue
        total = lam1 = ge3 = ge4 = 0
        for S in ns.connection_sets(g):
            G = ns.cayley_graph(g, S)
            if not nx.is_connected(G):
                continue
            total += 1
            # lambda <= 1
            lam = 0
            for u, v in G.edges():
                c = len(set(G[u]) & set(G[v]))
                if c > lam:
                    lam = c
                if lam > 1:
                    break
            if lam <= 1:
                lam1 += 1
            if gamma_ge_m(G, 3):
                ge3 += 1
            if gamma_ge_m(G, 4):
                ge4 += 1
        print("%-9s %5d %8d %8d %8d %8d"
              % (g.name, g.n, total, lam1, ge3, ge4), flush=True)

    print()
    print("Reading: 'lam<=1' counts graphs with every edge having <=1 common")
    print("neighbour.  'gamma>=3' counts graphs where no two vertices dominate")
    print("the complement.  'gamma>=4' counts graphs where no three do.")
    print()
    print("If gamma>=4 is common while gamma>=3 is rare, the round-5 advice is")
    print("confirmed: raising the target gamma opens the space up.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
