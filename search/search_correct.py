# -*- coding: utf-8 -*-
"""DECISIVE and CORRECTED search for Gamma-Theta counterexamples.

## The bug that was here

The Gamma-Theta conjecture is about a single graph G:

    gamma(G) = gamma_inf(G)  implies  gamma(G) = theta(G)

A counterexample is a graph G with gamma(G) = gamma_inf(G) < theta(G).

When searching Cayley graphs, one is tempted to write H = Cay(Gamma,S) and
also consider its complement.  The earlier scripts then computed, for a
"candidate" graph called H:

    gamma(H), alpha(H), theta(H), gamma_inf(H)

and reported a hit when gamma(H) = alpha(H) = gamma_inf(H) < theta(H).

**That is the right test for the graph H itself.**  The error was in the
bookkeeping: the same variable name `H` was used both for "the Cayley graph"
and for "the complement", and in the D14 hand-check the guard-move legality
was tested against H-adjacency while the game is played on the graph under
study.  See verify_d14.py for the corrected hand-check.

This script removes the ambiguity: it names the graph under study `X`, and
tests exactly the conjecture's condition on `X`:

    gamma(X) == gamma_inf(X)  and  gamma(X) < theta(X)

with gamma_inf computed on X (guards move along X-edges).

Both X = Cay(Gamma,S) and X = complement(Cay(Gamma,S)) are tested, because
either can be the counterexample.
"""
from __future__ import annotations

import itertools
import sys
import time

import networkx as nx

sys.path.insert(0, r"C:\Users\Lenovo\Desktop\one_project\search")
import nonabelian_scan as ns  # noqa: E402


def gamma_inf_le(X, k):
    """Is gamma_inf(X) <= k?  Guards move along X-edges (the graph under study).

    Returns (ok, surviving_sets, total_dominating_k_sets).
    """
    nodes = list(X.nodes())
    nbr = {v: set(X[v]) for v in nodes}          # X-edges: correct
    sets = ns.dominating_k_sets(X, k)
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


def test_graph(X):
    """Return a dict describing X, plus whether it is a counterexample."""
    n = X.number_of_nodes()
    g = ns.gamma_exact(X)
    a = ns.alpha_exact(X)
    t = ns.theta_exact(X)
    rec = dict(n=n, gamma=g, alpha=a, theta=t)
    if not (g < t):
        rec["status"] = "theta<=gamma"
        return rec
    ok, alive, total = gamma_inf_le(X, g)
    rec["ginf_ok"] = ok
    rec["alive"] = alive
    rec["total"] = total
    rec["status"] = "COUNTEREXAMPLE" if ok else "gamma_inf>gamma"
    return rec


def main() -> int:
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

    targets = sys.argv[1:] or ["D10", "D12", "A4", "D14"]
    t0 = time.time()
    grand = {"tested": 0, "g_lt_t": 0, "hits": 0}

    for name in targets:
        groups = [g for g in ns.groups_of_order_small() if g.name == name]
        if not groups:
            print("skip", name)
            continue
        g = groups[0]
        if g.is_abelian():
            continue
        print()
        print("=" * 70)
        print("group %s, order %d" % (g.name, g.n))
        tested = g_lt_t = hits = 0
        for S in ns.connection_sets(g):
            base = ns.cayley_graph(g, S)
            if not nx.is_connected(base):
                continue
            cands = [("Cay", base)]
            comp = nx.complement(base)
            if nx.is_connected(comp):
                cands.append(("complement", comp))
            for label, X in cands:
                tested += 1
                grand["tested"] += 1
                rec = test_graph(X)
                if rec["gamma"] < rec["theta"]:
                    g_lt_t += 1
                    grand["g_lt_t"] += 1
                if rec["status"] == "COUNTEREXAMPLE":
                    hits += 1
                    grand["hits"] += 1
                    print("  *** COUNTEREXAMPLE *** %s gamma=%d theta=%d "
                          "eternal %d/%d"
                          % (label, rec["gamma"], rec["theta"],
                             rec["alive"], rec["total"]), flush=True)
                    print("      S = %s" % (S,), flush=True)
                    print("      edges = %s"
                          % (sorted(tuple(sorted(e)) for e in X.edges()),),
                          flush=True)
                if tested % 200 == 0:
                    print("  tested %d, gamma<theta %d, hits %d, %.0fs"
                          % (tested, g_lt_t, hits, time.time() - t0), flush=True)
        print("  %s: tested=%d  gamma<theta=%d  COUNTEREXAMPLES=%d"
              % (g.name, tested, g_lt_t, hits), flush=True)

    print()
    print("=" * 70)
    print("TOTAL:", grand)
    print("elapsed %.1fs" % (time.time() - t0))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
