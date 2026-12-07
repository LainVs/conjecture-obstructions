# -*- coding: utf-8 -*-
"""K(n,3) for n = 10, 11: static conditions hold, does gamma_inf = 3 hold?"""
from __future__ import annotations

import itertools
import sys
import time

import networkx as nx


def kneser(n, r):
    verts = list(itertools.combinations(range(n), r))
    sets = [frozenset(v) for v in verts]
    G = nx.Graph()
    G.add_nodes_from(range(len(verts)))
    for i in range(len(verts)):
        for j in range(i + 1, len(verts)):
            if sets[i].isdisjoint(sets[j]):
                G.add_edge(i, j)
    return G, verts, sets


def run(n):
    r = 3
    t0 = time.time()
    H, verts, sets = kneser(n, r)
    G = nx.complement(H)
    N = G.number_of_nodes()
    print()
    print("=" * 72)
    print("K(%d,%d): %d vertices, %d edges, degree %s"
          % (n, r, N, H.number_of_edges(),
             sorted(set(d for _, d in H.degree()))))
    print("=" * 72)
    print("  alpha(G) = floor(%d/3) = %d" % (n, n // 3))
    theta = n - 2 * r + 2
    print("  theta(G) = chi(H) = %d   [Lovasz]" % theta)

    nodes = list(G.nodes())
    nbr = {v: set(G[v]) for v in nodes}

    # gamma >= 3 : no pair dominates
    print("  checking no pair dominates ...", flush=True)
    ge3 = True
    for a, b in itertools.combinations(nodes, 2):
        if len((nbr[a] | nbr[b]) | {a, b}) == N:
            ge3 = False
            break
    print("    gamma(G) >= 3 :", ge3)
    if not ge3:
        return None

    print("  enumerating dominating triples ...", flush=True)
    doms = []
    for a, b, c in itertools.combinations(nodes, 3):
        cov = (nbr[a] | nbr[b] | nbr[c]) | {a, b, c}
        if len(cov) == N:
            doms.append(frozenset((a, b, c)))
    print("    %d dominating triples  (%.0fs)" % (len(doms), time.time() - t0),
          flush=True)

    print("  eternal fixpoint ...", flush=True)
    alive = set(doms)
    rounds = 0
    changed = True
    while changed and alive:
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

    print()
    print("  survivors: %d" % len(alive))
    if alive:
        print("  *** COUNTEREXAMPLE at %d vertices ***" % N)
        D = min(alive, key=sorted)
        print("  triple of [%d]: %s" % (n, [sorted(verts[i]) for i in sorted(D)]))
        with open(r"C:\Users\Lenovo\Desktop\one_project\docs\k%d3-edges.txt" % n,
                  "w", encoding="utf-8") as f:
            f.write(repr(sorted(tuple(sorted(e)) for e in G.edges())))
        return dict(n=N, gamma=3, alpha=3, theta=theta, alive=len(alive))
    print("  gamma_inf(G) > 3, not a counterexample")
    return None


def main() -> int:
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass
    hits = []
    for n in (10, 11):
        r = run(n)
        if r:
            hits.append((n, r))
    print()
    print("=" * 72)
    print("hits:", hits)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
