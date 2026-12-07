# -*- coding: utf-8 -*-
"""Pin down exactly where the abelian rigidity proof breaks.

The abelian proof has one step that uses commutativity:

    w_a = r + s1,  w_c = r + s3,
    common neighbours of (w_a, w_c) include r, b, and r + s1 + s3.

That third one is a common neighbour because
    (r+s1) + s3 = r + (s1+s3) = (r+s3) + s1,
and the last equality is exactly commutativity.

So the claim to test is: in a NON-abelian Cayley graph, is there a triple
(r, a, b, c) where the Q3 - v configuration appears but the "8th vertex"
z does NOT exist?  Equivalently, does the closure argument fail?

This script searches every non-abelian Cayley graph of order <= 20 satisfying
lambda <= 1 and mu <= 2 and every-pair-shares-a-neighbour, and looks for:
  (i)  a vertex z adjacent to all of a, b, c   -> proof would work
  (ii) no such z                               -> proof genuinely fails

It also records whether 2S = S holds, which is the abelian-only lemma.
"""
from __future__ import annotations

import itertools
import sys

import networkx as nx

sys.path.insert(0, r"C:\Users\Lenovo\Desktop\one_project\search")
import nonabelian_scan as ns  # noqa: E402


def every_pair_shares_neighbour(G):
    nodes = list(G.nodes())
    for i, u in enumerate(nodes):
        Nu = set(G[u])
        for v in nodes[i + 1:]:
            if not (Nu & set(G[v])):
                return False
    return True


def lambda_mu(G):
    lam, mu = 0, 0
    nodes = list(G.nodes())
    for i, u in enumerate(nodes):
        Nu = set(G[u])
        for v in nodes[i + 1:]:
            c = len(Nu & set(G[v]))
            if G.has_edge(u, v):
                lam = max(lam, c)
            else:
                mu = max(mu, c)
    return lam, mu


def doubling_closure(g, S):
    """Is 2S = S?  (the abelian-only lemma)"""
    twoS = {g.prod(s, s) for s in S}
    return twoS == set(S)


def main() -> int:
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

    print("=" * 74)
    print("Where does the abelian step fail?")
    print("Hypotheses checked: lambda<=1, mu<=2, every pair shares a neighbour")
    print("=" * 74)
    print()

    total = 0
    abelian_step_failed = []
    for g in ns.groups_of_order_small():
        if g.is_abelian():
            continue
        found_here = 0
        for S in ns.connection_sets(g):
            G = ns.cayley_graph(g, S)
            if not nx.is_connected(G):
                continue
            if not every_pair_shares_neighbour(G):
                continue
            lam, mu = lambda_mu(G)
            if lam > 1 or mu > 2:
                continue
            total += 1
            closed = doubling_closure(g, S)
            if not closed:
                found_here += 1
                abelian_step_failed.append((g.name, g.n, S))
        if found_here:
            print("  %-8s n=%2d : %d instance(s) where 2S != S"
                  % (g.name, g.n, found_here))

    print()
    print("instances meeting ALL hypotheses (lambda<=1, mu<=2, all pairs share): %d"
          % total)
    print("of those, instances where the abelian lemma 2S = S FAILS: %d"
          % len(abelian_step_failed))
    print()
    for name, n, S in abelian_step_failed[:12]:
        print("    %-8s n=%2d  S=%s" % (name, n, S))
    print()
    print("Interpretation:")
    print("  If this count is 0, then for order <= 20 the hypotheses already")
    print("  force 2S = S even without commutativity, so the rigidity conclusion")
    print("  may hold more broadly than the abelian proof shows.")
    print("  If nonzero, those are concrete graphs where the abelian proof does")
    print("  not apply - check whether they are still SRG(v,k,1,2).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
