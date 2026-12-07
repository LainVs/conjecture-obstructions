# -*- coding: utf-8 -*-
"""Optimised non-abelian Cayley counterexample search, with stage accounting.

Correct logic for a graph X to be a Gamma-Theta counterexample:

    gamma(X) = gamma_inf(X) < theta(X)

Because  gamma <= alpha <= gamma_inf <= theta  (Burger et al.), this forces

    gamma(X) = alpha(X)            (necessary, cheap to test)
    theta(X) > gamma(X)            (necessary, cheap-ish)
    gamma_inf(X) = gamma(X)        (the real test)

So the pipeline is:

    stage 1: gamma, alpha          -> keep only gamma == alpha
    stage 2: theta                 -> keep only theta > gamma
    stage 3: gamma_inf fixpoint    -> decide

Every stage is counted and printed, so the output shows WHERE the candidates
die.  That is the useful information even when the answer is "zero
counterexamples".

The gamma_inf fixpoint enumerates all dominating k-sets with k = gamma.  For
gamma = 5 on 14 vertices that is up to C(14,5) = 2002 sets times 14 attacks, so
stage 3 is the slow part; stage 3 is only reached by stage-2 survivors.
"""
from __future__ import annotations

import itertools
import sys
import time

import networkx as nx

sys.path.insert(0, r"C:\Users\Lenovo\Desktop\one_project\search")
import nonabelian_scan as ns  # noqa: E402


def gamma_inf_le(X, k):
    """gamma_inf(X) <= k?  Guards move along X-edges (X is the graph studied)."""
    nodes = list(X.nodes())
    nbr = {v: set(X[v]) for v in nodes}
    sets = ns.dominating_k_sets(X, k)
    if not sets:
        return False, 0, 0
    total = len(sets)
    alive = set(sets)
    changed = True
    while changed:
        changed = False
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
    return len(alive) > 0, len(alive), total


def main() -> int:
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

    targets = sys.argv[1:] or ["D14"]
    t0 = time.time()

    for name in targets:
        groups = [g for g in ns.groups_of_order_small() if g.name == name]
        if not groups:
            print("skip", name)
            continue
        g = groups[0]
        if g.is_abelian():
            continue

        print()
        print("=" * 72)
        print("group %s, order %d" % (g.name, g.n))
        print("=" * 72)

        n_graphs = 0
        n_ga = 0
        n_th = 0
        n_hits = 0
        stage3_sizes = []

        for S in ns.connection_sets(g):
            base = ns.cayley_graph(g, S)
            if not nx.is_connected(base):
                continue
            cands = [("Cay", base)]
            comp = nx.complement(base)
            if nx.is_connected(comp):
                cands.append(("comp", comp))

            for label, X in cands:
                n_graphs += 1
                gm = ns.gamma_exact(X)
                al = ns.alpha_exact(X)
                if gm != al:
                    continue                      # stage 1 fails
                n_ga += 1

                th = ns.theta_exact(X)
                if not (th > gm):
                    continue                      # stage 2 fails
                n_th += 1

                ok, alive, total = gamma_inf_le(X, gm)
                stage3_sizes.append(total)
                if ok:
                    n_hits += 1
                    print("  *** COUNTEREXAMPLE *** %s gamma=%d theta=%d "
                          "eternal %d/%d" % (label, gm, th, alive, total),
                          flush=True)
                    print("      S = %s" % (S,), flush=True)
                    print("      edges = %s"
                          % (sorted(tuple(sorted(e)) for e in X.edges()),),
                          flush=True)
                if n_th % 25 == 0:
                    print("    stage3 reached %d (gamma=%d, %d dominating sets)"
                          "  %.0fs" % (n_th, gm, total, time.time() - t0),
                          flush=True)

        print()
        print("  %s summary" % g.name)
        print("    graphs tested            : %d" % n_graphs)
        print("    gamma == alpha           : %d" % n_ga)
        print("    and theta > gamma        : %d" % n_th)
        print("    COUNTEREXAMPLES          : %d" % n_hits)
        if stage3_sizes:
            print("    dominating sets at stage3: min=%d max=%d mean=%.0f"
                  % (min(stage3_sizes), max(stage3_sizes),
                     sum(stage3_sizes) / len(stage3_sizes)))
        print("    elapsed %.0fs" % (time.time() - t0), flush=True)

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
