# -*- coding: utf-8 -*-
"""Search for small counterexamples to the Gamma-Theta conjecture.

Target: graphs with  gamma(G) = alpha(G) = gamma_inf(G) < theta(G).

Certificate for theta > gamma that avoids computing chi exactly:
    theta(G) = chi(complement G) >= n / omega(G)
so if  n / omega(G) > gamma(G)  then  theta(G) > gamma(G).   (paper's own method)

Exact values used:
    gamma  : min dominating set        (ILP, scipy.optimize.milp)
    alpha  : max independent set       (ILP)
    omega  : max clique                (networkx exact branch and bound)
    gamma_inf : fixpoint over the dominating k-sets, k = gamma
"""
from __future__ import annotations

import itertools
import sys
import time

import networkx as nx
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds


# ---------------------------------------------------------------- exact params

def gamma_exact(G: nx.Graph) -> int:
    """Minimum dominating set size via ILP."""
    nodes = list(G.nodes())
    idx = {v: i for i, v in enumerate(nodes)}
    n = len(nodes)
    A = np.zeros((n, n))
    for v in nodes:
        A[idx[v], idx[v]] = 1.0
        for u in G[v]:
            A[idx[v], idx[u]] = 1.0
    res = milp(
        c=np.ones(n),
        constraints=LinearConstraint(A, lb=np.ones(n), ub=np.full(n, np.inf)),
        integrality=np.ones(n),
        bounds=Bounds(0, 1),
    )
    if not res.success:
        raise RuntimeError("gamma ILP failed: %s" % res.message)
    return int(round(res.fun))


def alpha_exact(G: nx.Graph) -> int:
    """Maximum independent set size via ILP."""
    nodes = list(G.nodes())
    idx = {v: i for i, v in enumerate(nodes)}
    n = len(nodes)
    edges = list(G.edges())
    A = np.zeros((max(1, len(edges)), n))
    for r, (u, v) in enumerate(edges):
        A[r, idx[u]] = 1.0
        A[r, idx[v]] = 1.0
    cons = []
    if edges:
        cons.append(LinearConstraint(A, lb=np.full(len(edges), -np.inf), ub=np.ones(len(edges))))
    res = milp(
        c=-np.ones(n),
        constraints=cons if cons else (),
        integrality=np.ones(n),
        bounds=Bounds(0, 1),
    )
    if not res.success:
        raise RuntimeError("alpha ILP failed: %s" % res.message)
    return int(round(-res.fun))


def omega_exact(G: nx.Graph) -> int:
    """Maximum clique size (exact)."""
    if G.number_of_edges() == 0:
        return 1
    clique, _ = nx.max_weight_clique(G, weight=None)
    return len(clique)


def theta_lower_bound(G: nx.Graph) -> float:
    """theta(G) = chi(complement) >= n / omega(G)."""
    return G.number_of_nodes() / omega_exact(G)


# ------------------------------------------------------- eternal domination

def dominating_k_sets(G: nx.Graph, k: int) -> list[frozenset]:
    """All dominating sets of G of size exactly k."""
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


def gamma_inf_at_most(G: nx.Graph, k: int) -> tuple[bool, int]:
    """Decide gamma_inf(G) <= k.

    Fixpoint: start with every dominating k-set, repeatedly drop any D that has an
    attack r it cannot answer with a defence still in the family.  The family that
    survives is the largest closed one; nonempty means the defender wins with k.

    Returns (ok, surviving_count).
    """
    nodes = list(G.nodes())
    nbr = {v: set(G[v]) for v in nodes}          # open neighbourhood
    sets = dominating_k_sets(G, k)
    if not sets:
        return False, 0
    alive = set(sets)

    changed = True
    while changed:
        changed = False
        for D in list(alive):
            Dl = list(D)
            # a set that covers everything but is attacked outside itself
            for r in nodes:
                if r in D:
                    continue
                # defender must move one guard from a vertex adjacent to r
                ok = False
                for v in Dl:
                    if v not in nbr[r]:
                        continue
                    D2 = frozenset((D - {v}) | {r})
                    if D2 in alive:
                        ok = True
                        break
                if not ok:
                    alive.discard(D)
                    changed = True
                    break
    return (len(alive) > 0), len(alive)


def gamma_inf_exact(G: nx.Graph, lo: int) -> int | None:
    """Smallest k in [lo, n] with gamma_inf <= k.  lo = alpha is a valid start."""
    n = G.number_of_nodes()
    for k in range(lo, n + 1):
        ok, _ = gamma_inf_at_most(G, k)
        if ok:
            return k
    return None


# ------------------------------------------------------------ graph families

def circulants(n: int):
    """All connected circulant graphs C_n(S), S symmetric, up to complement pair.

    We enumerate S as a subset of {1..floor(n/2)} (the +-classes), excluding the
    n/2 class for even n when it would make the graph disconnected (handled by the
    connectivity test instead of by hand).
    """
    half = n // 2
    classes = list(range(1, half + 1))
    for r in range(1, len(classes) + 1):
        for S in itertools.combinations(classes, r):
            G = nx.Graph()
            G.add_nodes_from(range(n))
            for s in S:
                if s == 0:
                    continue
                if 2 * s == n:
                    for v in range(n):
                        G.add_edge(v, (v + s) % n)
                else:
                    for v in range(n):
                        G.add_edge(v, (v + s) % n)
                        G.add_edge(v, (v - s) % n)
            if nx.is_connected(G):
                yield ("C%d(S=%s)" % (n, ",".join(map(str, S))), G)


def cayley_z2(d: int):
    """Cayley graphs on (Z/2)^d, connection sets up to complement."""
    n = 1 << d
    vecs = list(range(1, n))          # nonzero elements
    # connection set must be symmetric; in exponent 2 every set is symmetric
    for r in range(1, len(vecs) + 1):
        for S in itertools.combinations(vecs, r):
            if r > len(vecs) // 2 + 1:
                continue
            G = nx.Graph()
            G.add_nodes_from(range(n))
            for v in range(n):
                for s in S:
                    G.add_edge(v, v ^ s)
            if nx.is_connected(G):
                yield ("Z2^%d(S=%s)" % (d, ",".join(map(str, S))), G)


# ------------------------------------------------------------------- pipeline

def check(G: nx.Graph, name: str, verbose: bool = True) -> dict | None:
    n = G.number_of_nodes()
    g = gamma_exact(G)
    a = alpha_exact(G)
    if g != a:
        return None                                  # necessary condition fails
    w = omega_exact(G)
    lb = n / w
    if not (lb > g):
        return None                                  # theta > gamma not certified
    ok, cnt = gamma_inf_at_most(G, g)
    if not ok:
        return None                                  # gamma_inf > gamma
    hit = {
        "name": name,
        "n": n,
        "gamma": g,
        "alpha": a,
        "omega": w,
        "theta_lb": lb,
        "eternal_sets": cnt,
        "edges": sorted(tuple(sorted(e)) for e in G.edges()),
        "degrees": sorted(set(d for _, d in G.degree())),
    }
    if verbose:
        print("  *** COUNTEREXAMPLE ***", hit["name"],
              "n=%d gamma=%d alpha=%d omega=%d theta>=%.2f"
              % (n, g, a, w, lb), flush=True)
    return hit


def main() -> int:
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

    hits = []
    t0 = time.time()
    scanned = 0

    for n in range(4, 25):
        for name, G in circulants(n):
            scanned += 1
            try:
                hit = check(G, name)
            except Exception as exc:                 # noqa: BLE001
                print("  skip", name, type(exc).__name__, exc)
                continue
            if hit:
                hits.append(hit)
        print("n=%2d done  scanned=%5d  hits=%d  %.1fs"
              % (n, scanned, len(hits), time.time() - t0), flush=True)

    print("\n=== %d counterexamples in %d circulants, %.1fs ==="
          % (len(hits), scanned, time.time() - t0))
    for h in hits:
        print(h["name"], "n=%d" % h["n"], "gamma=%d" % h["gamma"],
              "theta>=%.2f" % h["theta_lb"])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
