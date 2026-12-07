# -*- coding: utf-8 -*-
"""Verify Gemini's D14 counterexample to the parallelogram step.

CLAIM (round 5).  Let Gamma = D14 = <rho, tau | rho^7 = tau^2 = 1,
tau rho tau = rho^-1>, and S = {tau, tau*rho, tau*rho^2, tau*rho^4}.
Then H = Cay(D14, S) satisfies
    lambda = 0,  mu <= 2   (so the round-4 hypotheses (i),(ii) hold)
and D = {rho, rho^2, rho^6} is a dominating triple of G = complement(H)
such that every single-guard move is blocked - the parallelogram step fails.

Also claimed: {0,1,2,4} is a (7,4,2) difference set in Z_7.

We check every part, including the claim that H is bipartite and that
D really dominates G.
"""
from __future__ import annotations

import itertools
import sys

import networkx as nx


# ------------------------------------------------------------------- D14

class D14:
    """Elements (k, e) meaning rho^k * tau^e, with e in {0,1}."""

    def __init__(self):
        self.elems = [(k, e) for k in range(7) for e in (0, 1)]
        self.idx = {x: i for i, x in enumerate(self.elems)}
        self.n = 14
        self.ident = (0, 0)

    def mul(self, a, b):
        # (rho^a tau^e)(rho^b tau^f) = rho^(a + (-1)^e b) tau^(e+f)
        k1, e1 = a
        k2, e2 = b
        if e1 == 0:
            return ((k1 + k2) % 7, e2)
        return ((k1 - k2) % 7, (1 + e2) % 2)

    def inv(self, a):
        for b in self.elems:
            if self.mul(a, b) == self.ident:
                return b
        raise RuntimeError("no inverse")


def build():
    g = D14()
    # S = {tau, tau rho, tau rho^2, tau rho^4} = {(0,1), (0,1)*(1,0), ...}
    tau = (0, 1)
    S = []
    for k in (0, 1, 2, 4):
        S.append(g.mul(tau, (k, 0)))
    S = tuple(S)
    return g, S


def cayley(g, S):
    G = nx.Graph()
    G.add_nodes_from(range(g.n))
    for i, x in enumerate(g.elems):
        for s in S:
            G.add_edge(i, g.idx[g.mul(x, s)])
    return G


def common_counts(G):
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


def main() -> int:
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

    print("=" * 70)
    print("STEP 0: is {0,1,2,4} a (7,4,2) difference set in Z_7?")
    D = {0, 1, 2, 4}
    diffs = {}
    for a in D:
        for b in D:
            if a == b:
                continue
            d = (a - b) % 7
            diffs[d] = diffs.get(d, 0) + 1
    print("   ordered difference counts:", sorted(diffs.items()))
    ok_ds = all(diffs.get(d, 0) == 2 for d in range(1, 7))
    print("   every nonzero diff appears exactly 2 times:", ok_ds)

    print()
    print("=" * 70)
    print("STEP 1: build H = Cay(D14, S) with S = {tau, tau rho, tau rho^2, tau rho^4}")
    g, S = build()
    print("   S =", S)
    H = cayley(g, S)
    print("   vertices:", H.number_of_nodes(), " edges:", H.number_of_edges())
    print("   degrees:", sorted(set(d for _, d in H.degree())))
    print("   connected:", nx.is_connected(H))
    print("   bipartite:", nx.is_bipartite(H))

    lam, mu = common_counts(H)
    print("   lambda =", lam, " mu =", mu)
    print("   round-4 hypotheses (i) lambda<=1 and (ii) mu<=2:",
          lam <= 1 and mu <= 2)

    print()
    print("=" * 70)
    print("STEP 2: does D = {rho, rho^2, rho^6} dominate G = complement(H)?")
    G = nx.complement(H)
    Dset = [g.idx[(1, 0)], g.idx[(2, 0)], g.idx[(6, 0)]]
    print("   D indices:", Dset, " ->", [(k, e) for (k, e) in [(1,0),(2,0),(6,0)]])
    closed = set()
    for d in Dset:
        closed |= set(G[d]) | {d}
    print("   |closed neighbourhood union| =", len(closed), "of", G.number_of_nodes())
    print("   D dominates G:", len(closed) == G.number_of_nodes())

    # no pair dominates
    nodes = list(G.nodes())
    pair_dom = False
    for u, v in itertools.combinations(nodes, 2):
        c = set(G[u]) | set(G[v]) | {u, v}
        if len(c) == len(nodes):
            pair_dom = True
            break
    print("   some pair dominates G (would give gamma<=2):", pair_dom)

    print()
    print("=" * 70)
    print("STEP 3: attack r = identity (1).  Can any single guard move defend?")
    r = g.idx[(0, 0)]
    print("   r = identity, in D?", r in Dset)
    for guard in Dset:
        # guard moves to r if adjacent in H
        adj = H.has_edge(guard, r)
        newD = [x for x in Dset if x != guard] + [r]
        # does newD still dominate G?
        cov = set()
        for d in newD:
            cov |= set(G[d]) | {d}
        dom = len(cov) == len(nodes)
        print("   move guard %s -> r : adjacent_in_H=%s  new set dominates G=%s"
              % ((g.elems[guard],), adj, dom))

    print()
    print("=" * 70)
    print("CONCLUSION")
    print("  If all three moves either are illegal in H or fail to dominate G,")
    print("  then D is a dominating triple that is NOT eternal - the round-4")
    print("  parallelogram step genuinely fails on this non-abelian group.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
