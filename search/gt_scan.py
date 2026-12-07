# -*- coding: utf-8 -*-
"""Exhaustive scan: circulants and their complements, n <= NMAX.

For every graph we compute
    gamma  exact (ILP)
    alpha  exact (ILP)
    theta  EXACT (= chromatic number of the complement, ILP) -- not just a bound
    gamma_inf exact (fixpoint over dominating k-sets)

A counterexample needs gamma == gamma_inf < theta.

Because gamma <= alpha <= gamma_inf <= theta, that is equivalent to
    gamma == alpha == gamma_inf  and  theta > alpha.

Output: docs/scan-circulants.md  (a table of everything that got past gamma==alpha)
"""
from __future__ import annotations

import io
import itertools
import sys
import time

import networkx as nx
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

sys.path.insert(0, r"C:\Users\Lenovo\Desktop\one_project\search")
import gt_search as s  # noqa: E402


def chi_exact(G: nx.Graph) -> int:
    """Exact chromatic number via ILP (small n only)."""
    nodes = list(G.nodes())
    idx = {v: i for i, v in enumerate(nodes)}
    n = len(nodes)
    if n == 0:
        return 0
    # variables: y_0..y_{n-1} (colour used), x_{v,c} (vertex v gets colour c)
    # minimise sum y ; subject to sum_c x_{v,c} = 1 ; x_{u,c}+x_{v,c} <= y_c for edges
    nv = n + n * n
    c = np.zeros(nv)
    c[:n] = 1.0
    rows = []
    lb = []
    ub = []
    # each vertex exactly one colour
    for v in range(n):
        row = np.zeros(nv)
        for cc in range(n):
            row[n + v * n + cc] = 1.0
        rows.append(row)
        lb.append(1.0)
        ub.append(1.0)
    # edge + colour: x_uc + x_vc - y_c <= 0
    for u, v in G.edges():
        for cc in range(n):
            row = np.zeros(nv)
            row[cc] = -1.0
            row[n + idx[u] * n + cc] = 1.0
            row[n + idx[v] * n + cc] = 1.0
            rows.append(row)
            lb.append(-np.inf)
            ub.append(0.0)
    A = np.array(rows)
    res = milp(
        c=c,
        constraints=LinearConstraint(A, lb=np.array(lb), ub=np.array(ub)),
        integrality=np.ones(nv),
        bounds=Bounds(0, 1),
    )
    if not res.success:
        raise RuntimeError("chi ILP failed: %s" % res.message)
    return int(round(res.fun))


def theta_exact(G: nx.Graph) -> int:
    return chi_exact(nx.complement(G))


def graph_key(G: nx.Graph) -> str:
    return nx.weisfeiler_lehman_graph_hash(G, iterations=4)


def main() -> int:
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    t0 = time.time()

    stats = {"graphs": 0, "gamma_eq_alpha": 0, "gamma_eq_alpha_theta_gt": 0,
             "gamma_inf_eq_alpha": 0, "counterexamples": 0}
    survivors = []          # gamma == alpha and theta > gamma
    counterexamples = []
    seen = set()

    for n in range(4, NMAX + 1):
        for name, G0 in s.circulants(n):
            for tag, G in (("", G0), ("^c", nx.complement(G0))):
                if not nx.is_connected(G):
                    continue
                h = graph_key(G)
                if h in seen:
                    continue
                seen.add(h)
                nm = name + tag
                stats["graphs"] += 1

                g = s.gamma_exact(G)
                a = s.alpha_exact(G)
                if g != a:
                    continue
                stats["gamma_eq_alpha"] += 1

                th = theta_exact(G)
                row = {
                    "name": nm, "n": n, "gamma": g, "alpha": a,
                    "omega": s.omega_exact(G), "theta": th,
                    "edges": sorted(tuple(sorted(e)) for e in G.edges()),
                }
                if not (th > g):
                    continue
                stats["gamma_eq_alpha_theta_gt"] += 1

                ok, cnt = s.gamma_inf_at_most(G, g)
                row["eternal_sets"] = cnt
                row["gamma_inf_le_gamma"] = ok
                survivors.append(row)
                if ok:
                    stats["gamma_inf_eq_alpha"] += 1
                    stats["counterexamples"] += 1
                    counterexamples.append(row)
                    print("  *** COUNTEREXAMPLE *** %s n=%d gamma=%d theta=%d"
                          % (nm, n, g, th), flush=True)

        print("n=%2d  graphs=%5d  g=a:%4d  g=a&th>g:%4d  ginf=a:%d  hits=%d  %.1fs"
              % (n, stats["graphs"], stats["gamma_eq_alpha"],
                 stats["gamma_eq_alpha_theta_gt"], stats["gamma_inf_eq_alpha"],
                 stats["counterexamples"], time.time() - t0), flush=True)

    print("\nstats:", stats)
    print("elapsed %.1fs" % (time.time() - t0))

    # ---- write the report
    out = r"C:\Users\Lenovo\Desktop\one_project\docs\scan-circulants.md"
    with io.open(out, "w", encoding="utf-8", newline="\n") as fh:
        fh.write("# Circulant scan, n = 4 .. %d\n\n" % NMAX)
        fh.write("Graphs scanned (connected circulants and their complements, "
                 "deduplicated): **%d**\n\n" % stats["graphs"])
        fh.write("| stage | count |\n|---|---|\n")
        fh.write("| `gamma == alpha` | %d |\n" % stats["gamma_eq_alpha"])
        fh.write("| and `theta > gamma` (exact theta) | %d |\n"
                 % stats["gamma_eq_alpha_theta_gt"])
        fh.write("| and `gamma_inf == gamma` | %d |\n" % stats["gamma_inf_eq_alpha"])
        fh.write("\n**Counterexamples found: %d**\n\n" % stats["counterexamples"])
        fh.write("## Everything that reached `gamma == alpha` and `theta > gamma`\n\n")
        fh.write("`gamma_inf` column: does the eternal fixpoint survive at k = gamma?\n\n")
        fh.write("| graph | n | gamma | alpha | omega | theta | gamma_inf<=gamma | eternal sets |\n")
        fh.write("|---|---|---|---|---|---|---|---|\n")
        for r in survivors:
            fh.write("| `%s` | %d | %d | %d | %d | %d | %s | %d |\n"
                     % (r["name"], r["n"], r["gamma"], r["alpha"], r["omega"],
                        r["theta"], "YES" if r["gamma_inf_le_gamma"] else "no",
                        r["eternal_sets"]))
        fh.write("\n")
        if counterexamples:
            fh.write("## Counterexamples (edge lists)\n\n")
            for r in counterexamples:
                fh.write("### `%s` n=%d gamma=%d theta=%d\n\n```\n%s\n```\n\n"
                         % (r["name"], r["n"], r["gamma"], r["theta"],
                            r["edges"]))
    print("saved:", out)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
