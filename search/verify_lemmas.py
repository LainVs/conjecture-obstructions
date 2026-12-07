# -*- coding: utf-8 -*-
"""Check the two lemmas the rigidity proof rests on, then collapse the search.

LEMMA A.  For H any graph, G = complement(H):
             {u,v} dominates G  <=>  u and v have NO common neighbour in H.
          Hence  gamma(G) >= 3  <=>  every two distinct vertices of H share a
          common neighbour.

LEMMA B.  H = Cay(Gamma, S), abelian, 0 not in S, S = -S.
          If every edge of H has exactly one common neighbour, then 2S = S.

LEMMA C (the rigidity theorem itself).
          If H is a connected abelian Cayley graph with
             (i) every edge has <= 1 common neighbour,
            (ii) every non-edge has <= 2 common neighbours,
           (iii) gamma(complement H) >= 3,
          then H is strongly regular with parameters (v, k, 1, 2).

CONSEQUENCE.  A counterexample whose complement is an abelian Cayley graph
must be SRG(v,k,1,2).  Integrality of the eigenvalues forces 4k-7 = d^2, so
    v = 1 + k + k(k-2)/2   with   k = (d^2+7)/4,  d odd.
The admissible v below 243 are 3, 9, 33, 99.
So there are only THREE sizes to check: v = 9, 33, 99.
"""
from __future__ import annotations

import itertools
import sys
import time

import networkx as nx

sys.path.insert(0, r"C:\Users\Lenovo\Desktop\one_project\search")
import gt_search as s  # noqa: E402


def dominates_pair(G: nx.Graph, u, v) -> bool:
    closed = {x: set(G[x]) | {x} for x in G}
    return len(closed[u] | closed[v]) == len(G)


def lemma_a_random(trials=200, seed=0):
    import random
    random.seed(seed)
    bad = 0
    for _ in range(trials):
        n = random.randint(4, 9)
        H = nx.gnp_random_graph(n, random.choice([0.2, 0.35, 0.5, 0.7]), seed=random.randint(0, 10**6))
        G = nx.complement(H)
        for u, v in itertools.combinations(G.nodes(), 2):
            dom = dominates_pair(G, u, v)
            common = len(set(H[u]) & set(H[v]))
            if dom != (common == 0):
                bad += 1
    return bad


def lemma_b_all(limit=22):
    """For every abelian Cayley graph of order <= limit: if all edges have
    exactly 1 common neighbour then 2S = S."""
    from verify_rigidity import small_abelian_groups, connection_sets, cayley, lambda_mu
    bad = []
    tested = 0
    for gname, elems, add, zero in small_abelian_groups(limit):
        for S in connection_sets(elems, add, zero):
            H = cayley(elems, add, zero, S)
            if not nx.is_connected(H):
                continue
            lam, _ = lambda_mu(H)
            if lam != 1:
                continue
            tested += 1
            two_S = {add(w, w) for w in S}
            if two_S != set(S):
                bad.append((gname, S))
    return tested, bad


def srg_parameters(limit=1000):
    """All (v,k) with 4k-7 a perfect square, v = 1+k+k(k-2)/2 <= limit."""
    out = []
    d = 1
    while True:
        k = (d * d + 7) // 4
        if 4 * k - 7 != d * d:
            d += 2
            continue
        v = 1 + k + k * (k - 2) // 2
        if v > limit:
            break
        if k >= 2:
            out.append((v, k, d))
        d += 2
    return out


def abelian_cayley_srg(v, k):
    """All abelian Cayley graphs on groups of order v that are SRG(v,k,1,2)."""
    from verify_rigidity import small_abelian_groups, connection_sets, cayley
    found = []
    for gname, elems, add, zero in small_abelian_groups(v):
        if len(elems) != v:
            continue
        nz = [e for e in elems if e != zero]
        # symmetric classes
        seen = set()
        classes = []
        for e in nz:
            if e in seen:
                continue
            neg = None
            for y in elems:
                if add(e, y) == zero:
                    neg = y
                    break
            seen.add(e)
            seen.add(neg)
            classes.append([e] if neg == e else [e, neg])
        need = k // 2 if k % 2 == 0 else (k - 1) // 2
        # handle self-inverse classes: they contribute 1 element each
        selfinv = [c for c in classes if len(c) == 1]
        pairs = [c for c in classes if len(c) == 2]
        for r_self in range(0, min(len(selfinv), k) + 1):
            if (k - r_self) % 2:
                continue
            r_pair = (k - r_self) // 2
            if r_pair > len(pairs):
                continue
            for cs in itertools.combinations(selfinv, r_self):
                for cp in itertools.combinations(pairs, r_pair):
                    S = set()
                    for c in cs:
                        S.update(c)
                    for c in cp:
                        S.update(c)
                    if len(S) != k:
                        continue
                    H = cayley(elems, add, zero, S)
                    if not nx.is_connected(H):
                        continue
                    if not is_srg_1_2_fast(H, k):
                        continue
                    found.append((gname, tuple(sorted(S, key=str))))
                    if len(found) > 50:
                        return found
    return found


def is_srg_1_2_fast(H: nx.Graph, k: int) -> bool:
    if set(d for _, d in H.degree()) != {k}:
        return False
    nodes = list(H.nodes())
    for i, u in enumerate(nodes):
        Nu = set(H[u])
        for v in nodes[i + 1:]:
            c = len(Nu & set(H[v]))
            if H.has_edge(u, v):
                if c != 1:
                    return False
            else:
                if c != 2:
                    return False
    return True


def main() -> int:
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

    print("=" * 70)
    print("LEMMA A: {u,v} dominates complement(H)  <=>  N_H(u) cap N_H(v) = {}")
    bad = lemma_a_random(300)
    print("  random graphs checked : 300")
    print("  mismatches            : %d" % bad)
    print()
    print("LEMMA B: all edges have 1 common nbr  =>  2S = S")
    tested, badb = lemma_b_all(22)
    print("  instances with lambda==1 : %d" % tested)
    print("  violations of 2S = S     : %d" % len(badb))
    for x in badb[:5]:
        print("    FAIL", x)
    print()
    print("CONSEQUENCE: admissible (v,k) with v <= 243")
    for v, k, d in srg_parameters(243):
        print("    v=%-4d k=%-3d  d=%-3d" % (v, k, d))
    print()
    print("=" * 70)
    print("Checking abelian Cayley SRG(v,k,1,2) for the three smaller sizes")
    for v, k, d in srg_parameters(243):
        if v == 3:
            continue
        t0 = time.time()
        found = abelian_cayley_srg(v, k)
        print("  v=%-4d k=%-3d : %d abelian Cayley realisation(s)  %.1fs"
              % (v, k, len(found), time.time() - t0), flush=True)
        for gname, S in found[:3]:
            print("        group %-10s S=%s" % (gname, S))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
