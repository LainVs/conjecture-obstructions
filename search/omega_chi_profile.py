# -*- coding: utf-8 -*-
"""For every non-abelian Cayley graph with gamma(complement) = 3, record the
two numbers that decide whether a counterexample is possible:

    omega(H)   and   chi(H)

A counterexample with gamma = alpha = 3 needs omega(H) = 3 (so alpha(G)=3) and
chi(H) >= 4 (so theta(G) >= 4).  Recording the (omega, chi) pairs over the whole
family shows exactly which requirement is the binding one.

Also records the true obstruction: how far chi(H) is from 4 when omega(H)=3.
"""
from __future__ import annotations

import itertools
import sys
import time
from collections import Counter

import networkx as nx

sys.path.insert(0, r"C:\Users\Lenovo\Desktop\one_project\search")
import nonabelian_scan as ns  # noqa: E402


def omega_of(G):
    return max((len(c) for c in nx.find_cliques(G)), default=1)


def main() -> int:
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

    t0 = time.time()
    print("=" * 78)
    print("For non-abelian Cayley H with gamma(complement H) = 3:")
    print("what are omega(H) and chi(H)?")
    print("=" * 78)
    print()
    print("A counterexample with gamma=alpha=3 needs omega(H)=3 AND chi(H)>=4.")

    for gname in ("S3", "D8", "Q8", "D10", "D12", "A4", "D14"):
        groups = [g for g in ns.groups_of_order_small() if g.name == gname]
        if not groups:
            continue
        g = groups[0]
        pairs = Counter()
        n_g3 = 0
        promising = []
        for S in ns.connection_sets(g):
            G = ns.cayley_graph(g, S)
            if not nx.is_connected(G):
                continue
            for tag, H in (("", G), ("^c", nx.complement(G))):
                if not nx.is_connected(H):
                    continue
                # gamma(complement H) = 3 ?
                if not (ns.gamma_exact(H) == 3):
                    continue
                n_g3 += 1
                w = omega_of(H)
                # chi of H only matters when omega=3; skip expensive call otherwise
                if w == 3:
                    chi = ns.chi_exact(H)
                    pairs[(w, chi)] += 1
                    if chi >= 4:
                        promising.append((gname, g.n, tag, S, w, chi))
                else:
                    pairs[(w, "skip")] += 1
        print()
        print("  %-5s n=%2d : graphs with gamma(complement)=3 : %d"
              % (gname, g.n, n_g3), flush=True)
        for key in sorted(pairs, key=lambda z: (str(z[0]), str(z[1]))):
            print("        omega=%s chi=%s : %d" % (key[0], key[1], pairs[key]),
                  flush=True)
        if promising:
            print("        *** PROMISING (omega=3, chi>=4) ***")
            for p in promising[:5]:
                print("           ", p)
    print()
    print("elapsed %.1fs" % (time.time() - t0))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
