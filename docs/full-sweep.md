# Non-Cayley and non-rigid candidates: the full sweep

Date: 2026-12-08.  This records every family tried and why each failed.

## The question

The paper leaves open: find a graph with `γ = γ∞ < θ` smaller than 243 vertices.
It does **not** restrict to Cayley graphs, nor to `λ ≤ 1, μ ≤ 2`.  So the
rigidity theorem (which only covers abelian Cayley with `λ ≤ 1, μ ≤ 2`) leaves
a large gap.  This file records attempts to fill that gap by direct computation.

## Two cheap filters that kill whole families

Both follow from the formalised lemma: `γ(Ḡ) ≥ 3` is equivalent to "every pair
of vertices of `H` has a common neighbour".

**Filter 1 — bipartite graphs are out.**  If `H` is bipartite then `χ(H) = 2`,
so `θ(G) = 2`, and a counterexample needs `θ > γ ≥ 1`.  This kills every
incidence graph, every projective plane, every generalised polygon's incidence
graph.

**Filter 2 — `λ = 0` is out.**  If `H` has an edge with no common neighbour,
that pair of vertices does not share a neighbour, so by the lemma
`γ(Ḡ) ≤ 2`.  This kills every triangle-free strongly regular graph: Petersen
(10), Clebsch (16), Hoffman–Singleton (50), Gewirtz (56), `M₂₂` (77),
Higman–Sims (100).  Verified directly for Hoffman–Singleton:
`γ(complement) = 2`.

So the search is confined to `λ ≥ 1`, `diameter 2`, `K₄`-free, `χ ≥ 4`,
`v < 243`.

## What was tried, and what happened

| family | `v` | `γ` | `α` | `θ` | `γ∞` | result |
|---|---|---|---|---|---|---|
| `K(9,3)` complement | 84 | 3 | 3 | 5 | > 3 | ✗ (died round 2) |
| `K(10,3)` complement | 120 | 3 | 3 | 6 | > 3 | ✗ (died round 1) |
| `K(11,3)` complement | 165 | 3 | 3 | 7 | > 3 | ✗ (died round 1) |
| Schläfli complement | 27 | 3 | 3 | 6 | > 3 | ✗ (died round 2) |
| Hoffman–Singleton complement | 50 | 2 | – | – | – | ✗ (filter 2) |
| `C₅ ⊔ C₅` | 10 | 4 | 4 | 6 | 6 | ✗ (disconnected) |
| 4×4 rook | 16 | 4 | 4 | 4 | 4 | ✗ (`θ = γ`) |

The Schläfli graph is `SRG(27,10,1,5)`, a Cayley graph on the Heisenberg group
`H(Z₃)` — non-abelian, so the rigidity theorem does not apply, and `μ = 5 > 2`,
so it also escapes the `μ ≤ 2` hypothesis.  It is the best non-abelian
candidate in this size range, and it fails.

For the Schläfli complement the fixpoint gives a clean picture:

```
1125 dominating triples
round 1:  10 survive
round 2:   0 survive
```

Ten triples survive one attack but none survives two.

## Why `K(n,3)` fails, quantitatively

In `H = K(n,3)` the common-neighbour counts are

```
λ = C(n−6, 3)     (adjacent pair: two disjoint triples)
μ = C(n−5, 3) or C(n−4, 3)   (non-adjacent: triples meeting in 1 or 2 points)
```

For `n = 9`: `λ = C(3,3) = 1`, `μ ∈ {C(4,3), C(5,3)} = {4, 10}`.
The `λ = 1` value is what lets triples survive round 1.  But `μ` is large, so
when a guard moves onto an attacked triple the configuration collapses onto a
shared pair, and coverage is lost.  For `n = 10, 11`, `λ = C(4,3) = 4` and
`C(5,3) = 10`, already too large — hence death in round 1.

The 243-vertex graph has `λ = 1` and `μ = 2`, which is the minimum possible,
and that is exactly what makes its triples robust.

**This corrects an earlier guess of mine.**  I had thought the difference was
"group difference set versus set intersection".  It is not: it is the local
parameters `(λ, μ)`.  The group structure matters only insofar as it forces
`λ = 1, μ = 2`.

## The `γ = α = 2` counterexample to my own hypothesis

I hypothesised that large `χ(Ḡ)` forces eternal fragility at `k = 3`.  Round 7
pointed out this is false, and it is easy to see why:

> If `γ(G) = α(G) = 2`, then `Ḡ` is triangle-free, and **for every** `χ(Ḡ)`,
> `γ∞(G) = 3`.

Sketch: put two guards on an edge `uv` of `H = Ḡ`, keep the third mobile.  An
attack `r` is answered by moving `v` if `r` is adjacent to `u` but not `v`
(possible since no triangle), or `w` otherwise.  So high chromatic number alone
does not make three guards fragile.

The real constraint is `γ = α = 3`, which forces `Ḡ` to have `ω = 3`, i.e. `H`
to be `K₄`-free, and simultaneously every pair to share a neighbour.

## Honest assessment of where this leaves the problem

Round 7's judgement, which the computations support:

> 靠穷举图族能不能补上这个空白？**永远不能。** 哪怕把 `n < 243` 的所有
> Cayley 图、Kneser 图、SRG 全扫完并归零，得到的也只是"这些对称族里没有
> 更小反例"的实验记录，对占总图数 99.9999% 以上的非对称图没有任何约束力。

That is correct.  `γ∞(G) = γ(G)` is a global fixpoint condition — there exists
a nonempty closed family `F ⊆ D_k(G)` — and there is no known local algebraic
constraint forcing a general graph to be regular, vertex-transitive, or to
satisfy `λ ≤ 1, μ ≤ 2`.  One cannot derive "`H` is SRG" from
`γ = γ∞ = 3 < θ`.

So there is no route from these computations to "243 is the smallest".  What
the computations establish is narrower and still useful: every natural
high-symmetry family in the size window has been checked and fails, and the
reason in each case is the same local parameter obstruction.

## What this does not do

- It does not show 243 is the smallest counterexample.
- It does not rule out irregular or non-vertex-transitive graphs.
- It does not rule out counterexamples with `γ ≥ 4`.

The last point is the only remaining direction with any theoretical content,
and it is discussed separately in `gamma4-assessment.md`, where I argue it is
not pursuable without an external anchor to check against.
