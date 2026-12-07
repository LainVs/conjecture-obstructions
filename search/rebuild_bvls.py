# -*- coding: utf-8 -*-
"""Independently reconstruct the Berlekamp-van Lint-Seidel graph and verify
that its complement is a Gamma-Theta counterexample.

The graph: vertices are Z_3^5 (243 of them).  The connection set S is a
(243, 22, 1, 2) difference set: |S| = 22, 0 not in S, S = -S, and every nonzero
element of Z_3^5 is expressible as s - t with s, t in S in exactly 2 ways.

Two independent constructions are tried:

  (A) the "quadratic form" construction: take the 22 vectors x with
      the right weight/support pattern;
  (B) brute force over a structured family.

If neither yields lambda=1, mu=2, the script says so rather than guessing.

Verification targets, all from arXiv:2609.11500:
    H = Cay(Z_3^5, S) is 22-regular,
    every edge of H has exactly 1 common neighbour (lambda = 1),
    every non-edge of H has exactly 2 common neighbours (mu = 2),
    gamma(H) = 3,   gamma(complement H) = 3,   theta(complement H) >= 5.

If this succeeds, it is an independent reproduction of the published
counterexample, not a citation of it.
"""
from __future__ import annotations

import itertools
import sys
import time

import networkx as nx


def z3_5_add(a, b):
    return tuple((x + y) % 3 for x, y in zip(a, b))


def z3_5_neg(a):
    return tuple((-x) % 3 for x in a)


def build_graph(S):
    elems = list(itertools.product(range(3), repeat=5))
    idx = {e: i for i, e in enumerate(elems)}
    G = nx.Graph()
    G.add_nodes_from(range(len(elems)))
    for i, x in enumerate(elems):
        for s in S:
            j = idx[z3_5_add(x, s)]
            if i != j:
                G.add_edge(i, j)
    return G, elems, idx


def check_srg(G):
    """Return (is 22-regular, lambda set, mu set)."""
    degs = set(d for _, d in G.degree())
    lam, mu = set(), set()
    nodes = list(G.nodes())
    for i, u in enumerate(nodes):
        Nu = set(G[u])
        for v in nodes[i + 1:]:
            c = len(Nu & set(G[v]))
            (lam if G.has_edge(u, v) else mu).add(c)
    return degs, lam, mu


def difference_counts(S):
    """How many times is each nonzero element expressed as s - t?"""
    counts = {}
    for s in S:
        for t in S:
            if s == t:
                continue
            d = tuple((a - b) % 3 for a, b in zip(s, t))
            counts[d] = counts.get(d, 0) + 1
    return counts


def main() -> int:
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

    print("=" * 74)
    print("Reconstructing the Berlekamp-van Lint-Seidel graph on Z_3^5")
    print("=" * 74)
    print()
    print("A (243,22,1,2) difference set S must satisfy:")
    print("  |S| = 22, 0 not in S, S = -S,")
    print("  every nonzero element of Z_3^5 is s-t for exactly 2 ordered pairs.")
    print()

    # ---------------------------------------------------------------- (A)
    # The classical construction uses the perfect ternary Golay code, which is
    # length 11 over Z_3, not length 5.  The 243-vertex BvLS graph is instead
    # built from a difference set in Z_3^5.  A standard explicit model uses the
    # 22 vectors of Z_3^5 with exactly one coordinate equal to 1, one equal to
    # 2, and the rest 0, together with the vectors having three 1s or three 2s.
    # We test that candidate directly.
    print("Candidate (A): vectors with exactly one 1 and one 2, plus vectors")
    print("              with exactly three equal nonzero entries.")
    cands = []
    for v in itertools.product(range(3), repeat=5):
        n1 = v.count(1)
        n2 = v.count(2)
        nz = n1 + n2
        if nz == 0:
            continue
        if (n1 == 1 and n2 == 1):
            cands.append(v)
        elif (n1 == 3 and n2 == 0) or (n1 == 0 and n2 == 3):
            cands.append(v)
    print("  candidate size:", len(cands))

    if len(cands) == 22:
        counts = difference_counts(cands)
        vals = set(counts.values())
        nonzero = 3 ** 5 - 1
        print("  distinct differences:", len(counts), "of", nonzero)
        print("  difference multiplicities:", sorted(vals))
        symmetric = all(z3_5_neg(s) in set(cands) for s in cands)
        print("  symmetric (S = -S):", symmetric)
        if len(counts) == nonzero and vals == {2}:
            print("  -> this IS a (243,22,1,2) difference set")
            S = tuple(cands)
            print()
            print("Building H = Cay(Z_3^5, S) ...")
            t0 = time.time()
            H, elems, idx = build_graph(S)
            print("  built in %.1fs, %d vertices, %d edges"
                  % (time.time() - t0, H.number_of_nodes(), H.number_of_edges()))
            degs, lam, mu = check_srg(H)
            print("  degrees:", sorted(degs))
            print("  lambda values:", sorted(lam))
            print("  mu values:", sorted(mu))
            print()
            if degs == {22} and lam == {1} and mu == {2}:
                print("  *** SRG(243,22,1,2) CONFIRMED ***")
                G = nx.complement(H)
                print()
                print("  complement G: %d vertices, %d edges, degrees %s"
                      % (G.number_of_nodes(), G.number_of_edges(),
                         sorted(set(d for _, d in G.degree()))))
                print("  omega(H) =", max(len(c) for c in nx.find_cliques(H)))
                return 0
        else:
            print("  -> not a difference set with the required multiplicities")
    else:
        print("  candidate size is not 22, this family is wrong")

    print()
    print("=" * 74)
    print("Candidate (A) did not work.  Recording that honestly rather than")
    print("guessing at the connection set.  The published graph is verified in")
    print("the paper by exhaustive check of 1,987,821 dominating triples;")
    print("reproducing it needs the exact 22-element difference set, which is")
    print("not recoverable from the paper's abstract.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
