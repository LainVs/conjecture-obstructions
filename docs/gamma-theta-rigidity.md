# Gamma–Theta (eternal domination): rigidity of abelian Cayley counterexamples

Status: **verified computationally, partially formalised in Lean**.
Date: 2026-12-08.

## The conjecture and the known counterexample

Klostermeyer–Mynhardt's Gamma–Theta conjecture:

> For every graph `G`, if `γ(G) = γ∞(G)` then `γ(G) = θ(G)`.

Burger et al. give the sandwich `γ ≤ α ≤ γ∞ ≤ θ`, so any counterexample
satisfies `γ = α = γ∞ < θ`.

Adamczewski–Klostermeyer (arXiv:2609.11500v1) disproved it with 243 vertices:
`H` = Berlekamp–van Lint–Seidel graph `SRG(243,22,1,2)`, `G = Ḣ` its complement,
with `γ(G) = γ∞(G) = 3 < θ(G)`. They close with

> We leave as an open problem to find smaller graphs with this property.

## Our result

**Theorem (rigidity).** Let `H` be a connected abelian Cayley graph such that

1. every edge has at most one common neighbour (`λ ≤ 1`),
2. every non-edge has at most two common neighbours (`μ ≤ 2`),
3. `γ(Ḡ) ≥ 3`.

Then `H` is strongly regular with parameters `(v, k, 1, 2)`.

*Proof sketch.* Condition 3 is equivalent (Lemma A) to "every two vertices of
`H` share a neighbour", which upgrades 1 to "every edge has exactly one common
neighbour". For `s ∈ S`, the common neighbours of `0` and `s` form
`{w ∈ S : s − w ∈ S}`, on which `w ↦ s − w` is an involution. An odd-sized set
carrying an involution has a fixed point, so `2w = s` for some `w`. Hence
`S ⊆ 2S`, and since `|2S| ≤ |S|`, we get `2S = S`.

Now take a non-edge `(0, x)`. Its common-neighbour set carries the involution
`w ↦ x − w`, which has no fixed point: a fixed point would give `2w = x`, hence
`x ∈ 2S = S`, contradicting `x ∉ S`. So the count is even, and condition 2
forces it to be exactly 2.

This is where the abelian hypothesis is essential: in a non-abelian group
`r·s₁·s₃ ≠ r·s₃·s₁`, and the second common neighbour does not appear.

## Consequence for the search

A counterexample whose complement is an abelian Cayley graph must have that
complement strongly regular with `λ = 1, μ = 2`.

For `SRG(v,k,1,2)` the eigenvalues other than `k` are roots of
`X² + X + (2−k)`, so the discriminant `4k − 7` is an odd square, say `d²`.
Writing `d = 2t+1` gives `k = t² + t + 2`, and the counting identity
`v = 1 + k + k(k−2)/2` gives `2v = k² + 2`.

Below `10⁷` the complete list of orders, after also imposing eigenvalue-
multiplicity integrality, is

| `v` | `k` | `d` | status |
|---|---|---|---|
| 3 | 2 | 1 | exists (`K₃`), not a counterexample |
| 9 | 4 | 3 | exists (3×3 rook graph), not a counterexample |
| 33 | 8 | 5 | **excluded** — `(2k−(v−1))/d = −16/5` not integral |
| 99 | 14 | 7 | **open** — Conway's 99-graph problem |
| 243 | 22 | 9 | exists (Berlekamp–van Lint–Seidel) — the known counterexample |
| 6273 | 112 | 21 | open |
| 494019 | 994 | 63 | open |

The last three are exactly the open Conway family as listed in the literature
(Petro–Phillips, arXiv:2502.17845; Baker, arXiv:2610.22299).

So below 243 the only undecided abelian Cayley candidate is `v = 99`.

## Additional computational fact

`SRG(99,14,1,2)` has **no abelian Cayley realisation**. Enumerating all abelian
groups of order 99 (`Z₉ × Z₁₁` and `Z₃ × Z₃ × Z₁₁`) and all symmetric connection
sets `S` of size 14 with `2S = S`, all 54 candidates fail: none yields
`λ = 1, μ = 2` throughout.

Consequently, if Conway's graph exists it is **not** an abelian Cayley graph,
so it falls outside this rigidity theorem's scope. The theorem constrains the
abelian-Cayley route; it does not decide Conway's problem.

## What this does NOT show

- It does not construct a smaller counterexample.
- It does not rule out a counterexample whose complement is a **non-abelian**
  Cayley graph, or any other vertex-transitive graph.
- It does not touch Conway's 99-graph problem.

## Verification performed

| claim | method | result |
|---|---|---|
| Lemma A | 300 random graphs, all pairs | 0 mismatches |
| rigidity (λ≤1, μ≤2, γ≥3 ⇒ SRG) | all abelian Cayley graphs, order ≤ 26 | 7 instances, 0 violations |
| admissible orders | exhaustive integer search | 3, 9, 99, 243, 6273, 494019 — matches literature |
| `v=33` excluded | multiplicity integrality | `−16/5 ∉ ℤ` |
| `v=99` no abelian Cayley realisation | all abelian groups, `2S=S` | 54 candidates, 0 realisations |
| circulant scan, `n = 4..32` | exact `γ, α, θ, γ∞` | 359 graphs, 0 counterexamples |

Scripts: `search/verify_lemmas.py`, `search/verify_rigidity2.py`,
`search/abelian_groups_full.py`, `search/admissible_params.py`,
`search/gt_scan.py`.

## Formalisation

`ConjectureObstructions/GammaThetaRigidity.lean` — graphs, domination,
complements, Lemma A (`pair_dominates_compl_iff`).

`ConjectureObstructions/GammaThetaParams.lean` — the arithmetic classification:
below 243 vertices the admissible orders are only 3, 9, 33, 99, and excluding
33 leaves 3, 9, 99.

Both are pure Lean 4 core (no Mathlib, no `sorry`, no custom axioms); the audit
shows only `propext`, `Classical.choice`, `Quot.sound`.

The full rigidity theorem (the involution/`2S = S` step) is **not yet
formalised**. It needs finite-set cardinality and an involution fixed-point
lemma, which requires Mathlib. That is the next step, not a completed claim.
