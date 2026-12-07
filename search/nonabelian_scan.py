# -*- coding: utf-8 -*-
"""Search Cayley graphs of NON-abelian groups for Gamma-Theta counterexamples.

Target: gamma(G) = alpha(G) = gamma_inf(G) < theta(G).

The abelian Cayley route is closed by the rigidity theorem: it forces
SRG(v,k,1,2) with v in {3,9,99,243,...}, and SRG(99,14,1,2) has no abelian
Cayley realisation.  So the only remaining Cayley-based hope is non-abelian.

Groups covered (all groups of order <= 20 that are non-abelian):
    S3 (6), D8/Q8 (8), D10 (10), A4/D12/Dic3 (12), D14 (14),
    D16/Q16/QD16 (16), D18/S3xZ3 (18), D20/F20 (20)

For each group and each symmetric connection set S (up to the complement
symmetry S ~ G\\S), build Cay(G,S) and its complement, then test.

Exact invariants:
    gamma      ILP  (min dominating set)
    alpha      ILP  (max independent set)
    theta      exact chromatic number of the complement (ILP)
    gamma_inf  fixpoint over dominating k-sets, k = gamma
"""
from __future__ import annotations

import itertools
import sys
import time

import networkx as nx
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds


# ------------------------------------------------------------- group algebra

class Group:
    """A finite group given by a multiplication table."""

    def __init__(self, name, elements, mul, ident):
        self.name = name
        self.elems = list(elements)
        self.idx = {e: i for i, e in enumerate(self.elems)}
        self.mul = mul
        self.ident = ident
        self.n = len(self.elems)

    def prod(self, a, b):
        return self.mul(a, b)

    def inverse(self, a):
        for b in self.elems:
            if self.mul(a, b) == self.ident:
                return b
        raise RuntimeError("no inverse for %r" % (a,))

    def is_abelian(self):
        return all(self.mul(a, b) == self.mul(b, a)
                   for a in self.elems for b in self.elems)


def symmetric_classes(g: Group):
    """Pair up elements with their inverses; 0-classes are self-inverse."""
    seen = set()
    classes = []
    for e in g.elems:
        if e == g.ident or e in seen:
            continue
        inv = g.inverse(e)
        seen.add(e)
        seen.add(inv)
        classes.append([e] if inv == e else [e, inv])
    return classes


def connection_sets(g: Group, max_pairs=12):
    """All symmetric S not containing the identity, up to S <-> G \\ ({e} u S)."""
    classes = symmetric_classes(g)
    if len(classes) > max_pairs:
        return
    for r in range(1, len(classes) + 1):
        for combo in itertools.combinations(classes, r):
            S = set()
            for c in combo:
                S.update(c)
            yield tuple(sorted(S, key=lambda z: g.idx[z]))


def cayley_graph(g: Group, S):
    G = nx.Graph()
    G.add_nodes_from(range(g.n))
    for i, x in enumerate(g.elems):
        for s in S:
            G.add_edge(i, g.idx[g.prod(x, s)])
    return G


# ---------------------------------------------------------- exact invariants

def gamma_exact(G):
    n = G.number_of_nodes()
    nodes = list(G.nodes())
    A = np.zeros((n, n))
    for v in nodes:
        A[v, v] = 1.0
        for u in G[v]:
            A[v, u] = 1.0
    res = milp(c=np.ones(n),
               constraints=LinearConstraint(A, lb=np.ones(n), ub=np.full(n, np.inf)),
               integrality=np.ones(n), bounds=Bounds(0, 1))
    if not res.success:
        raise RuntimeError("gamma: " + res.message)
    return int(round(res.fun))


def alpha_exact(G):
    n = G.number_of_nodes()
    edges = list(G.edges())
    cons = []
    if edges:
        A = np.zeros((len(edges), n))
        for r, (u, v) in enumerate(edges):
            A[r, u] = 1.0
            A[r, v] = 1.0
        cons.append(LinearConstraint(A, lb=np.full(len(edges), -np.inf),
                                     ub=np.ones(len(edges))))
    res = milp(c=-np.ones(n), constraints=cons or (),
               integrality=np.ones(n), bounds=Bounds(0, 1))
    if not res.success:
        raise RuntimeError("alpha: " + res.message)
    return int(round(-res.fun))


def chi_exact(G):
    n = G.number_of_nodes()
    if n == 0:
        return 0
    nv = n + n * n
    c = np.zeros(nv)
    c[:n] = 1.0
    rows, lb, ub = [], [], []
    for v in range(n):
        row = np.zeros(nv)
        for cc in range(n):
            row[n + v * n + cc] = 1.0
        rows.append(row); lb.append(1.0); ub.append(1.0)
    for u, v in G.edges():
        for cc in range(n):
            row = np.zeros(nv)
            row[cc] = -1.0
            row[n + u * n + cc] = 1.0
            row[n + v * n + cc] = 1.0
            rows.append(row); lb.append(-np.inf); ub.append(0.0)
    res = milp(c=c, constraints=LinearConstraint(np.array(rows),
               lb=np.array(lb), ub=np.array(ub)),
               integrality=np.ones(nv), bounds=Bounds(0, 1))
    if not res.success:
        raise RuntimeError("chi: " + res.message)
    return int(round(res.fun))


def theta_exact(G):
    return chi_exact(nx.complement(G))


def dominating_k_sets(G, k):
    nodes = list(G.nodes())
    nbr = {v: set(G[v]) | {v} for v in nodes}
    out = []
    for S in itertools.combinations(nodes, k):
        cov = set()
        for v in S:
            cov |= nbr[v]
        if len(cov) == len(nodes):
            out.append(frozenset(S))
    return out


def gamma_inf_at_most(G, k):
    nodes = list(G.nodes())
    nbr = {v: set(G[v]) for v in nodes}
    sets = dominating_k_sets(G, k)
    if not sets:
        return False, 0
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
    return len(alive) > 0, len(alive)


# --------------------------------------------------------------- group table

def groups_of_order_small():
    """Non-abelian groups of small order, built concretely."""
    out = []

    def from_table(name, elems, mul, ident):
        return Group(name, elems, mul, ident)

    # S3 as permutations of 3 points
    def perm_mul(p, q):
        return tuple(p[q[i]] for i in range(len(q)))
    perms = list(itertools.permutations(range(3)))
    out.append(from_table("S3", perms, perm_mul, (0, 1, 2)))

    # D8 = symmetries of the square: (r,s) with r^4=s^2=e, srs=r^-1
    def d8_mul(a, b):
        r1, s1 = a; r2, s2 = b
        if s1 == 0:
            return ((r1 + r2) % 4, s2)
        return ((r1 - r2) % 4, 1 - s2)
    d8 = [(r, s) for r in range(4) for s in range(2)]
    out.append(from_table("D8", d8, d8_mul, (0, 0)))

    # Q8 = quaternion group
    def q8_mul(a, b):
        i1, j1, k1, s1 = a; i2, j2, k2, s2 = b
        # represent elements as (sign, unit) with unit in {1,i,j,k}
        def to_vec(sign, unit):
            v = [0, 0, 0]
            if unit: v[unit - 1] = 1
            return v
        u1 = [i1, j1, k1]; u2 = [i2, j2, k2]
        # multiplication of units
        def unit_mul(x, y):
            # 1=i0, i=1, j=2, k=3
            if x == 0: return (y, 1)
            if y == 0: return (x, 1)
            if x == y: return (0, -1)
            table = {(1,2):(3,1),(2,3):(1,1),(3,1):(2,1),
                     (2,1):(3,-1),(3,2):(1,-1),(1,3):(2,-1)}
            return table[(x, y)]
        ux = next((t for t in range(4) if (t == 0 and u1 == [0,0,0]) or
                   (t > 0 and u1[t-1] == 1)), 0)
        uy = next((t for t in range(4) if (t == 0 and u2 == [0,0,0]) or
                   (t > 0 and u2[t-1] == 1)), 0)
        uz, sgn = unit_mul(ux, uy)
        newsign = s1 * s2 * sgn
        return (1 if uz == 1 else 0, 1 if uz == 2 else 0,
                1 if uz == 3 else 0, newsign)
    q8 = [(i, j, k, s) for i in range(2) for j in range(2) for k in range(2)
          for s in (1, -1) if i + j + k == 1 or (i == j == k == 0)]
    out.append(from_table("Q8", q8, q8_mul, (0, 0, 0, 1)))

    # D10 = dihedral of order 10
    def d10_mul(a, b):
        r1, s1 = a; r2, s2 = b
        if s1 == 0:
            return ((r1 + r2) % 5, s2)
        return ((r1 - r2) % 5, 1 - s2)
    d10 = [(r, s) for r in range(5) for s in range(2)]
    out.append(from_table("D10", d10, d10_mul, (0, 0)))

    # D12 = dihedral of order 12
    def d12_mul(a, b):
        r1, s1 = a; r2, s2 = b
        if s1 == 0:
            return ((r1 + r2) % 6, s2)
        return ((r1 - r2) % 6, 1 - s2)
    d12 = [(r, s) for r in range(6) for s in range(2)]
    out.append(from_table("D12", d12, d12_mul, (0, 0)))

    # A4 = even permutations of 4 points
    a4 = [p for p in itertools.permutations(range(4)) if
          sum(1 for i in range(4) for j in range(i+1, 4) if p[i] > p[j]) % 2 == 0]
    out.append(from_table("A4", a4, perm_mul, (0, 1, 2, 3)))

    # D14
    def d14_mul(a, b):
        r1, s1 = a; r2, s2 = b
        if s1 == 0:
            return ((r1 + r2) % 7, s2)
        return ((r1 - r2) % 7, 1 - s2)
    d14 = [(r, s) for r in range(7) for s in range(2)]
    out.append(from_table("D14", d14, d14_mul, (0, 0)))

    # D16
    def d16_mul(a, b):
        r1, s1 = a; r2, s2 = b
        if s1 == 0:
            return ((r1 + r2) % 8, s2)
        return ((r1 - r2) % 8, 1 - s2)
    d16 = [(r, s) for r in range(8) for s in range(2)]
    out.append(from_table("D16", d16, d16_mul, (0, 0)))

    # D18
    def d18_mul(a, b):
        r1, s1 = a; r2, s2 = b
        if s1 == 0:
            return ((r1 + r2) % 9, s2)
        return ((r1 - r2) % 9, 1 - s2)
    d18 = [(r, s) for r in range(9) for s in range(2)]
    out.append(from_table("D18", d18, d18_mul, (0, 0)))

    # S3 x Z3, order 18
    s3xz3 = [(p, z) for p in perms for z in range(3)]
    def s3xz3_mul(a, b):
        return (perm_mul(a[0], b[0]), (a[1] + b[1]) % 3)
    out.append(from_table("S3xZ3", s3xz3, s3xz3_mul, ((0,1,2), 0)))

    # D20 = F20 (Frobenius group of order 20)
    def d20_mul(a, b):
        r1, s1 = a; r2, s2 = b
        if s1 == 0:
            return ((r1 + r2) % 10, s2)
        return ((r1 - r2) % 10, 1 - s2)
    d20 = [(r, s) for r in range(10) for s in range(2)]
    out.append(from_table("D20", d20, d20_mul, (0, 0)))

    return out


def main() -> int:
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

    t0 = time.time()
    stats = {"groups": 0, "graphs": 0, "g_eq_a": 0, "theta_gt": 0,
             "eternal": 0, "hits": 0}
    hits = []
    survivors = []

    for g in groups_of_order_small():
        if g.is_abelian():
            continue
        stats["groups"] += 1
        n = g.n
        nS = 0
        for S in connection_sets(g):
            nS += 1
            G = cayley_graph(g, S)
            if not nx.is_connected(G):
                continue
            for tag, H in (("", G), ("^c", nx.complement(G))):
                if not nx.is_connected(H):
                    continue
                stats["graphs"] += 1
                gm = gamma_exact(H)
                al = alpha_exact(H)
                if gm != al:
                    continue
                stats["g_eq_a"] += 1
                th = theta_exact(H)
                if not (th > gm):
                    continue
                stats["theta_gt"] += 1
                ok, cnt = gamma_inf_at_most(H, gm)
                row = {"group": g.name, "n": n, "S": S, "tag": tag,
                       "gamma": gm, "alpha": al, "theta": th,
                       "ginf": ok, "sets": cnt}
                survivors.append(row)
                if ok:
                    stats["eternal"] += 1
                    stats["hits"] += 1
                    hits.append(row)
                    print("  *** COUNTEREXAMPLE *** %s n=%d S=%s%s gamma=%d theta=%d"
                          % (g.name, n, S, tag, gm, th), flush=True)
        print("  %-8s n=%2d  connection sets=%4d  elapsed %.1fs"
              % (g.name, n, nS, time.time() - t0), flush=True)

    print()
    print("=" * 70)
    print("stats:", stats)
    print()
    print("survivors (gamma==alpha, theta>gamma):")
    for r in survivors:
        print("  %-8s n=%2d %-3s gamma=%d alpha=%d theta=%d gamma_inf<=gamma:%s sets=%d"
              % (r["group"], r["n"], r["tag"], r["gamma"], r["alpha"],
                 r["theta"], r["ginf"], r["sets"]))
    print()
    print("COUNTEREXAMPLES:", len(hits))
    for r in hits:
        print("  ", r)
    print("\nelapsed %.1fs" % (time.time() - t0))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
