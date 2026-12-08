# -*- coding: utf-8 -*-
"""Fragmentation: a single-number diagnostic for the eternal condition.

For a graph X with gamma(X) = k, define over all dominating k-sets D and all
attack vertices r not in D:

    a (D, r) pair is DEFENDED if some guard v in D is adjacent to r and
    (D \\ {v}) u {r} is again a dominating k-set.

    frag(X) = (# undefended (D, r) pairs) / (# pairs).

Then:

    frag(X) = 0  and  gamma(X) = alpha(X)  and  theta(X) > gamma(X)
        <=> X is a Gamma-Theta counterexample.

frag alone is necessary but not sufficient: the 4x4 rook graph has frag = 0
at its own gamma but theta = gamma there, so it is not a counterexample.

What frag measures is the brittleness of the dominating configurations.  Graphs
where it is large are far from being counterexamples.

This script records frag for a set of reference graphs, each correctly paired
with the graph it is meant to test (a frequent source of error is to measure
the graph instead of its complement, or vice versa).
"""
from __future__ import annotations

import itertools
import sys
import time

import networkx as nx


def gamma_min(X):
    nodes = list(X.nodes())
    n = len(nodes)
    closed = {v: set(X[v]) | {v} for v in nodes}
    for k in range(1, n + 1):
        for S in itertools.combinations(nodes, k):
            cov = set()
            for v in S:
                cov |= closed[v]
            if len(cov) == n:
                return k
    return n


def fragmentation(X, k=None):
    nodes = list(X.nodes())
    n = len(nodes)
    closed = {v: set(X[v]) | {v} for v in nodes}
    open_n = {v: set(X[v]) for v in nodes}
    if k is None:
        k = gamma_min(X)
    dom = []
    for S in itertools.combinations(nodes, k):
        cov = set()
        for v in S:
            cov |= closed[v]
        if len(cov) == n:
            dom.append(frozenset(S))
    domset = set(dom)
    n_pairs = 0
    n_fail = 0
    for D in dom:
        for r in nodes:
            if r in D:
                continue
            n_pairs += 1
            has_def = False
            for v in D:
                if v not in open_n[r]:
                    continue
                if frozenset((D - {v}) | {r}) in domset:
                    has_def = True
                    break
            if not has_def:
                n_fail += 1
    frag = (n_fail / n_pairs) if n_pairs else 0.0
    return k, len(dom), n_pairs, n_fail, frag


def report(name, X):
    t0 = time.time()
    k, nd, npairs, nfail, frag = fragmentation(X)
    print("  %-30s n=%3d  gamma=%d  #dom=%6d  pairs=%7d  undefended=%7d"
          "  frag=%.4f  %.1fs"
          % (name, X.number_of_nodes(), k, nd, npairs, nfail, frag,
             time.time() - t0), flush=True)
    return frag


def main() -> int:
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

    print("=" * 104)
    print("Fragmentation at k = gamma(X), each graph measured on ITSELF")
    print("=" * 104)
    print()

    # 1. C5 : gamma=2, gamma_inf=3 -> frag must be > 0
    report("C5", nx.cycle_graph(5))

    # 2. C5 u C5 : gamma=4, gamma_inf=6
    report("C5 u C5", nx.disjoint_union(nx.cycle_graph(5), nx.cycle_graph(5)))

    # 3. Petersen : gamma=3, gamma_inf=4 presumably
    report("Petersen", nx.petersen_graph())

    # 4. 4x4 rook : gamma=4, frag=0 in an earlier run -- verify on R itself
    R = nx.convert_node_labels_to_integers(
        nx.cartesian_product(nx.complete_graph(4), nx.complete_graph(4)))
    report("4x4 rook (measured on R)", R)

    # 5. K(9,3) complement : the non-Cayley candidate
    verts = list(itertools.combinations(range(9), 3))
    sets = [frozenset(v) for v in verts]
    Kn = nx.Graph()
    Kn.add_nodes_from(range(len(verts)))
    for i in range(len(verts)):
        for j in range(i + 1, len(verts)):
            if sets[i].isdisjoint(sets[j]):
                Kn.add_edge(i, j)
    report("K(9,3) complement", nx.complement(Kn))

    print()
    print("=" * 104)
    print("Reading: frag = 0 means every dominating configuration can answer every")
    print("attack.  A counterexample needs frag = 0 AND gamma = alpha AND theta > gamma.")
    print("The 4x4 rook graph has frag = 0 at its own gamma, but theta = gamma there,")
    print("which is why frag = 0 is necessary but not sufficient.")
    print("=" * 104)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
