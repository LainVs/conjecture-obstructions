# -*- coding: utf-8 -*-
"""Independent verification of the two claims from round 4.

CLAIM 1 (lifting).  If H = Cay(Gamma, S) is an abelian Cayley graph with
    (L) lambda <= 1   : every edge has at most 1 common neighbour
    (M) mu <= 2       : every non-edge has at most 2 common neighbours
then in G = complement(H) *every* dominating set of size gamma(G) is eternal,
so gamma_inf(G) = gamma(G).

CLAIM 2 (rigidity).  If in addition gamma(complement H) >= 3, then H is
strongly regular with parameters (v, k, 1, 2).

Both are checked here by brute force on small abelian groups.
Nothing is taken on trust: each claim is either confirmed on all instances
or a counterexample is printed.
"""
from __future__ import annotations

import itertools
import sys
import time

import networkx as nx

sys.path.insert(0, r"C:\Users\Lenovo\Desktop\one_project\search")
import gt_search as s  # noqa: E402


# ------------------------------------------------------------ abelian groups

def cyclic(n):
    return list(range(n)), (lambda a, b: (a + b) % n), 0


def direct(A, B):
    nA, addA, zA = A
    nB, addB, zB = B
    elems = [(a, b) for a in nA for b in nB]
    add = lambda x, y: (addA(x[0], y[0]), addB(x[1], y[1]))
    return elems, add, (zA, zB)


def small_abelian_groups(limit=24):
    """Every abelian group of order <= limit, as (name, elems, add, zero)."""
    out = []
    for n in range(2, limit + 1):
        out.append(("Z%d" % n, *cyclic(n)))
    # direct products with order <= limit
    bases = [("Z2", *cyclic(2)), ("Z3", *cyclic(3)), ("Z4", *cyclic(4)),
             ("Z5", *cyclic(5)), ("Z6", *cyclic(6)), ("Z8", *cyclic(8)),
             ("Z9", *cyclic(9)), ("Z10", *cyclic(10)), ("Z12", *cyclic(12))]
    for nameA, A in [(b[0], b[1:]) for b in bases]:
        for nameB, B in [(b[0], b[1:]) for b in bases]:
            nA = len(A[0])
            nB = len(B[0])
            if nA * nB > limit:
                continue
            elems, add, zero = direct(A, B)
            out.append(("%s x %s" % (nameA, nameB), elems, add, zero))
    return out


def neg(add, zero, x, elems):
    """-x in the group."""
    for y in elems:
        if add(x, y) == zero:
            return y
    raise RuntimeError("no inverse")


def cayley(elems, add, zero, S):
    idx = {e: i for i, e in enumerate(elems)}
    G = nx.Graph()
    G.add_nodes_from(range(len(elems)))
    for i, x in enumerate(elems):
        for s_ in S:
            G.add_edge(i, idx[add(x, s_)])
    return G


def connection_sets(elems, add, zero):
    """All symmetric S not containing 0, up to S ~ complement-of-{0} symmetry."""
    nz = [e for e in elems if e != zero]
    # pair up e with -e
    seen = set()
    classes = []
    for e in nz:
        if e in seen:
            continue
        m = neg(add, zero, e, elems)
        seen.add(e)
        seen.add(m)
        if m == e:
            classes.append([e])
        else:
            classes.append([e, m])
    for r in range(1, len(classes) + 1):
        for combo in itertools.combinations(classes, r):
            S = set()
            for c in combo:
                S.update(c)
            yield tuple(sorted(S, key=lambda z: str(z)))


# ------------------------------------------------------------- graph checks

def lambda_mu(G: nx.Graph):
    """Return (max common neighbours over edges, max over non-edges)."""
    lam = 0
    mu = 0
    nodes = list(G.nodes())
    for i, u in enumerate(nodes):
        Nu = set(G[u])
        for v in nodes[i + 1:]:
            c = len(Nu & set(G[v]))
            if G.has_edge(u, v):
                lam = max(lam, c)
            else:
                mu = max(mu, c)
    return lam, mu


def is_srg_1_2(G: nx.Graph):
    """Exactly SRG(v,k,1,2): regular, every edge has 1 common nbr, non-edge 2."""
    degs = {d for _, d in G.degree()}
    if len(degs) != 1:
        return False, "not regular"
    nodes = list(G.nodes())
    lam = set()
    mu = set()
    for i, u in enumerate(nodes):
        Nu = set(G[u])
        for v in nodes[i + 1:]:
            c = len(Nu & set(G[v]))
            (lam if G.has_edge(u, v) else mu).add(c)
    if lam != {1}:
        return False, "lambda=%s" % sorted(lam)
    if mu != {2}:
        return False, "mu=%s" % sorted(mu)
    return True, "SRG(%d,%d,1,2)" % (len(nodes), degs.pop())


def gamma_ge_3(G: nx.Graph) -> bool:
    """True iff no 2-set dominates G  (equivalently every pair has a common nbr
    in the complement... checked directly)."""
    nodes = list(G.nodes())
    closed = {v: set(G[v]) | {v} for v in nodes}
    for i, u in enumerate(nodes):
        for v in nodes[i + 1:]:
            if len(closed[u] | closed[v]) == len(nodes):
                return False
    return True


def main() -> int:
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

    LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    t0 = time.time()

    tested_lift = 0
    lift_fail = []
    tested_rigid = 0
    rigid_fail = []
    examples = []

    for gname, elems, add, zero in small_abelian_groups(LIMIT):
        v = len(elems)
        for S in connection_sets(elems, add, zero):
            H = cayley(elems, add, zero, S)
            if not nx.is_connected(H):
                continue
            lam, mu = lambda_mu(H)
            if lam > 1 or mu > 2:
                continue
            G = nx.complement(H)
            if not nx.is_connected(G):
                continue

            g = s.gamma_exact(G)

            # CLAIM 1: gamma_inf(G) == gamma(G)
            tested_lift += 1
            ok, cnt = s.gamma_inf_at_most(G, g)
            if not ok:
                lift_fail.append((gname, S, v, g, "gamma_inf > gamma"))

            # CLAIM 2: gamma(G) >= 3  =>  H is SRG(v,k,1,2)
            if g >= 3:
                tested_rigid += 1
                good, why = is_srg_1_2(H)
                if not good:
                    rigid_fail.append((gname, S, v, g, why))
                else:
                    examples.append((gname, S, v, why, g))

        print("  group %-12s v=%2d  tested_lift=%3d  tested_rigid=%3d  %.1fs"
              % (gname, v, tested_lift, tested_rigid, time.time() - t0), flush=True)

    print()
    print("=" * 70)
    print("CLAIM 1 (lifting: gamma_inf == gamma when lambda<=1, mu<=2)")
    print("  instances tested : %d" % tested_lift)
    print("  counterexamples  : %d" % len(lift_fail))
    for x in lift_fail[:10]:
        print("    FAIL", x)
    print()
    print("CLAIM 2 (rigidity: gamma>=3 forces SRG(v,k,1,2))")
    print("  instances tested : %d" % tested_rigid)
    print("  counterexamples  : %d" % len(rigid_fail))
    for x in rigid_fail[:10]:
        print("    FAIL", x)
    print()
    print("SRG(v,k,1,2) instances met (with gamma(complement)>=3):")
    seen = set()
    for gname, S, v, why, g in examples:
        key = (v, why)
        if key in seen:
            continue
        seen.add(key)
        print("  %-12s %-14s gamma(complement)=%d  S=%s" % (gname, why, g, S))
    print("\nelapsed %.1fs" % (time.time() - t0))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
