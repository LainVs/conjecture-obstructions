# -*- coding: utf-8 -*-
"""K(9,3): compute gamma, alpha and gamma_inf exactly, using theory for theta.

For H = K(n,3), with G = complement(H):

  alpha(G) = omega(H) = floor(n/3)                  [clique = disjoint triples]
  theta(G) = chi(H)   = n - 2*3 + 2 = n - 4         [Lovasz, Kneser's conjecture]
  gamma(G) = 3  iff every pair of triples has a common disjoint triple,
                 which needs n >= 9.

So for n = 9: gamma = alpha = 3 < 5 = theta.  The only thing left is the
dynamic condition gamma_inf(G) = 3, which is what this script decides.

No ILP is used, so it runs fast: the Kneser chi value is a theorem, not a
computation.
"""
from __future__ import annotations

import itertools
import sys
import time

import networkx as nx


def kneser(n, r):
    verts = list(itertools.combinations(range(n), r))
    idx = {v: i for i, v in enumerate(verts)}
    G = nx.Graph()
    G.add_nodes_from(range(len(verts)))
    sets = [frozenset(v) for v in verts]
    for i in range(len(verts)):
        for j in range(i + 1, len(verts)):
            if sets[i].isdisjoint(sets[j]):
                G.add_edge(i, j)
    return G, verts, sets


def dominating_triples(G, nodes, nbr):
    """All dominant 3-sets of G."""
    out = []
    N = len(nodes)
    for a, b, c in itertools.combinations(nodes, 3):
        cov = (nbr[a] | nbr[b] | nbr[c]) | {a, b, c}
        if len(cov) == N:
            out.append(frozenset((a, b, c)))
    return out


def check_gamma_ge_3(G):
    """No pair of distinct vertices dominates G."""
    nodes = list(G.nodes())
    for a, b in itertools.combinations(nodes, 2):
        if len((set(G[a]) | set(G[b])) | {a, b}) == len(nodes):
            return False
    return True


def main() -> int:
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

    n = 9
    r = 3
    t0 = time.time()
    H, verts, sets = kneser(n, r)
    G = nx.complement(H)
    N = G.number_of_nodes()
    print("=" * 72)
    print("K(%d,%d): H has %d vertices, %d edges, degree %s"
          % (n, r, H.number_of_nodes(), H.number_of_edges(),
             sorted(set(d for _, d in H.degree()))))
    print("=" * 72)

    # alpha(G) = omega(H) = max number of pairwise disjoint triples
    wH = n // r
    print()
    print("  alpha(G) = omega(H) = floor(%d/%d) = %d" % (n, r, wH))
    # verify by finding a clique of that size in H
    clique = []
    used = set()
    for v, s in zip(range(len(sets)), sets):
        if s.isdisjoint(used):
            clique.append(v)
            used |= s
    print("    witness clique in H (disjoint triples): %d vertices" % len(clique))
    print("    (so alpha(G) >= %d; cannot exceed floor(n/r) = %d)"
          % (len(clique), wH))

    # gamma(G) >= 3 by direct check
    print()
    print("  checking gamma(G) >= 3 (no pair dominates) ...", flush=True)
    ge3 = check_gamma_ge_3(G)
    print("    gamma(G) >= 3 :", ge3)

    # theta(G) = chi(H) = n - 2r + 2 by Lovasz
    theta = n - 2 * r + 2
    print()
    print("  theta(G) = chi(H) = n - 2r + 2 = %d   [Lovasz]" % theta)

    print()
    print("  static preconditions gamma = alpha = 3 < theta = %d : %s"
          % (theta, ge3 and wH == 3 and theta > 3))

    if not (ge3 and wH == 3 and theta > 3):
        return 0

    print()
    print("  enumerating dominating triples of G ...", flush=True)
    nodes = list(G.nodes())
    nbr = {v: set(G[v]) for v in nodes}
    doms = dominating_triples(G, nodes, nbr)
    print("    %d dominating triples  (%.0fs)" % (len(doms), time.time() - t0),
          flush=True)

    print()
    print("  running the eternal fixpoint at k = 3 ...", flush=True)
    alive = set(doms)
    rounds = 0
    changed = True
    while changed:
        changed = False
        rounds += 1
        for D in list(alive):
            Dl = list(D)
            for rr in nodes:
                if rr in D:
                    continue
                ok = False
                for v in Dl:
                    if v not in nbr[rr]:
                        continue
                    if frozenset((D - {v}) | {rr}) in alive:
                        ok = True
                        break
                if not ok:
                    alive.discard(D)
                    changed = True
                    break
        print("    round %2d: alive %d / %d  (%.0fs)"
              % (rounds, len(alive), len(doms), time.time() - t0), flush=True)
        if not alive:
            break

    print()
    print("=" * 72)
    print("  eternal survivors: %d of %d" % (len(alive), len(doms)))
    if alive:
        print()
        print("  *** GAMMA_INF(G) = 3  ->  COUNTEREXAMPLE AT 84 VERTICES ***")
        print("  *** smaller than the published 243-vertex example      ***")
        print()
        D = min(alive, key=sorted)
        print("  an eternal dominating triple (as index set):", sorted(D))
        print("  as triples of [9]:",
              [sorted(verts[i]) for i in sorted(D)])
        with open(r"C:\Users\Lenovo\Desktop\one_project\docs\k93-edges.txt",
                  "w", encoding="utf-8") as f:
            f.write(repr(sorted(tuple(sorted(e)) for e in G.edges())))
        print("  edge list written to docs/k93-edges.txt")
    else:
        print("  gamma_inf(G) > 3, so K(9,3) is NOT a counterexample")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())