# -*- coding: utf-8 -*-
"""Decisive check: among non-abelian Cayley graphs with gamma == alpha and
theta > gamma, does any have gamma_inf == gamma?

If yes, that is a Gamma-Theta counterexample smaller than 243.

This is the only remaining gap in the non-abelian Cayley search.  Earlier
stages filtered to graphs where the numerical preconditions hold; the eternal
domination fixpoint decides it.

gamma_inf is computed by the fixpoint over dominating k-sets with k = gamma:
start from all dominating gamma-sets and repeatedly discard any set that has an
attack it cannot answer with a defence still in the family.
"""
from __future__ import annotations

import itertools
import sys
import time

import networkx as nx

sys.path.insert(0, r"C:\Users\Lenovo\Desktop\one_project\search")
import nonabelian_scan as ns  # noqa: E402


def gamma_inf_equals_gamma(H, k):
    """Does the eternal fixpoint survive at k?  Returns (ok, surviving, total)."""
    nodes = list(H.nodes())
    nbr = {v: set(H[v]) for v in nodes}
    sets = ns.dominating_k_sets(H, k)
    if not sets:
        return False, 0, 0
    total = len(sets)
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
    return len(alive) > 0, len(alive), total


def main() -> int:
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

    target = sys.argv[1] if len(sys.argv) > 1 else "D14"
    t0 = time.time()

    groups = [g for g in ns.groups_of_order_small() if g.name == target]
    if not groups:
        print("no such group:", target, "->",
              [g.name for g in ns.groups_of_order_small()])
        return 2
    g = groups[0]
    if g.is_abelian():
        print("%s is abelian, skipped" % target)
        return 0

    checked = 0
    hits = []
    print("group %s, order %d" % (g.name, g.n))
    print()
    for S in ns.connection_sets(g):
        G = ns.cayley_graph(g, S)
        if not nx.is_connected(G):
            continue
        for tag, H in (("", G), ("^c", nx.complement(G))):
            if not nx.is_connected(H):
                continue
            gm = ns.gamma_exact(H)
            al = ns.alpha_exact(H)
            if gm != al:
                continue
            th = ns.theta_exact(H)
            if not (th > gm):
                continue
            checked += 1
            ok, alive, total = gamma_inf_equals_gamma(H, gm)
            if ok:
                rec = dict(group=g.name, n=g.n, S=S, tag=tag,
                           gamma=gm, alpha=al, theta=th,
                           alive=alive, total=total)
                hits.append(rec)
                print("  *** COUNTEREXAMPLE *** n=%d %s gamma=%d theta=%d "
                      "eternal sets %d/%d"
                      % (g.n, tag, gm, th, alive, total), flush=True)
                print("      S = %s" % (S,), flush=True)
                print("      edges = %s"
                      % (sorted(tuple(sorted(e)) for e in H.edges()),), flush=True)
            if checked % 50 == 0:
                print("  checked %d candidates, %d hits, %.1fs"
                      % (checked, len(hits), time.time() - t0), flush=True)

    print()
    print("=" * 70)
    print("group %s: candidates checked = %d, counterexamples = %d"
          % (g.name, checked, len(hits)))
    print("elapsed %.1fs" % (time.time() - t0))
    for h in hits:
        print("  ", h)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
