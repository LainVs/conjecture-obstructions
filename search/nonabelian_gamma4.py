# -*- coding: utf-8 -*-
"""Search for counterexamples with gamma >= 4 in non-abelian Cayley graphs.

Round 5 argued that gamma = 3 is over-constrained (it forces every PAIR to
share a neighbour, hence lambda = 1 via the rigidity theorem), while gamma >= 4
only forces every TRIPLE to share a neighbour.  The data in
gamma4_opens_space.py confirms gamma >= 4 is far more common.

So: among graphs with gamma >= 4, does any satisfy
    gamma = alpha = gamma_inf < theta ?

We do not require lambda <= 1 or mu <= 2 - those were artefacts of the
gamma = 3 rigidity route.  A genuine counterexample only needs the three
numerical conditions.

Strategy: filter first on gamma == alpha (cheap-ish, and necessary), then
compute theta exactly, then gamma_inf.
"""
from __future__ import annotations

import itertools
import sys
import time

import networkx as nx

sys.path.insert(0, r"C:\Users\Lenovo\Desktop\one_project\search")
import nonabelian_scan as ns  # noqa: E402


def main() -> int:
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

    t0 = time.time()
    stats = {"graphs": 0, "g_eq_a": 0, "theta_gt": 0, "eternal": 0}
    survivors = []
    hits = []

    for g in ns.groups_of_order_small():
        if g.is_abelian():
            continue
        cnt = 0
        for S in ns.connection_sets(g):
            G = ns.cayley_graph(g, S)
            if not nx.is_connected(G):
                continue
            for tag, H in (("", G), ("^c", nx.complement(G))):
                if not nx.is_connected(H):
                    continue
                stats["graphs"] += 1
                cnt += 1
                gm = ns.gamma_exact(H)
                al = ns.alpha_exact(H)
                if gm != al:
                    continue
                stats["g_eq_a"] += 1
                th = ns.theta_exact(H)
                if not (th > gm):
                    continue
                stats["theta_gt"] += 1
                ok, nset = ns.gamma_inf_at_most(H, gm)
                row = dict(group=g.name, n=g.n, S=S, tag=tag,
                           gamma=gm, alpha=al, theta=th, ginf=ok, sets=nset)
                survivors.append(row)
                if ok:
                    stats["eternal"] += 1
                    hits.append(row)
                    print("  *** COUNTEREXAMPLE *** %s n=%d %s gamma=%d theta=%d"
                          % (g.name, g.n, tag, gm, th), flush=True)
        print("  %-9s n=%2d  graphs=%5d  gamma==alpha=%3d  theta>gamma=%3d  %.1fs"
              % (g.name, g.n, cnt, stats["g_eq_a"], stats["theta_gt"],
                 time.time() - t0), flush=True)

    print()
    print("=" * 72)
    print("stats:", stats)
    print()
    print("survivors (gamma==alpha, theta>gamma):", len(survivors))
    for r in survivors:
        print("  %-9s n=%2d %-3s gamma=%d alpha=%d theta=%d ginf<=gamma:%s"
              % (r["group"], r["n"], r["tag"], r["gamma"], r["alpha"],
                 r["theta"], r["ginf"]))
    print()
    print("COUNTEREXAMPLES:", len(hits))
    for r in hits:
        print("   ", r)
    print("elapsed %.1fs" % (time.time() - t0))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
