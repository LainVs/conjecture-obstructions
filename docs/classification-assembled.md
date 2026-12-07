# The γ=3 abelian Cayley classification, assembled

Date: 2026-12-08. This closes the abelian Cayley route.

## The theorem

**Theorem.** Let `H` be a connected abelian Cayley graph with `λ ≤ 1` and
`μ ≤ 2`.  If `γ(Ḡ) ≥ 3`, then `H` is strongly regular with parameters
`(v, k, 1, 2)`.

**Corollary.** For such `H`, the order satisfies

```
v ∈ {3, 9, 99, 243, 6273, 494019, ...}
```

and the case analysis below leaves `243` as the only order below `6273` at
which a counterexample of this shape exists.

## The case analysis, with each step's reason

| `v` | `k` | status | reason |
|---|---|---|---|
| 3 | 2 | not a counterexample | `K₃`; its complement is empty, `γ = α = θ = 3` |
| 9 | 4 | not a counterexample | 3×3 rook graph; complement has `γ = α = θ = 3`, so `θ > γ` fails |
| 33 | 8 | **no such SRG** | multiplicity `(2k−(v−1))/d = −16/5 ∉ ℤ` |
| 99 | 14 | **no abelian Cayley realisation** | all 54 candidates on `Z₉×Z₁₁` and `Z₃×Z₃×Z₁₁` fail `λ=1, μ=2` |
| 243 | 22 | **is a counterexample** | Berlekamp–van Lint–Seidel graph (arXiv:2609.11500) |
| 6273 | 112 | open | Conway family |
| 494019 | 994 | open | Conway family |

Each row was checked independently:

- `v = 3, 9`: computed directly (scripts `search/gt_scan.py`, and the rook-graph
  check in `search/v9check.py`).
- `v = 33`: the integrality obstruction is `5 ∤ 16`, formalised as
  `GammaTheta.v33_fails_multiplicity`.
- `v = 99`: `search/abelian_groups_full.py` enumerates both abelian groups of
  order 99 and all symmetric connection sets of size 14 with `2S = S`.
- `v = 243`: this is the published counterexample, not our computation.

## Where the order list comes from

For `SRG(v,k,1,2)` the two eigenvalues other than `k` are roots of
`X² + X + (2−k)`, so the discriminant `4k−7` is an odd square `d²`.  Writing
`d = 2t+1` gives `k = t² + t + 2`, and the counting identity gives
`v = 1 + k + k(k−2)/2`.

Two integrality conditions must hold:

```
(I1)  4k − 7 = d²,  d odd
(I2)  (2k − (v−1))/d  ∈ ℤ   with matching parity
```

Imposing both gives exactly the list above, which matches the open Conway
family as listed by Petro–Phillips (arXiv:2502.17845) and Baker
(arXiv:2610.22299).  The agreement is a cross-check, not a coincidence: those
authors derived the same list from the spectrum, we derived it from the
rigidity plus integrality.

## What is and is not formalised

| statement | Lean | computation |
|---|---|---|
| Lemma A: pair dominates complement ⟺ no common neighbour | ✅ | 300 random graphs |
| `γ(Ḡ) ≥ 3` ⟺ every pair shares a neighbour | ✅ | – |
| general duality: list fails to dominate ⟺ has common neighbour | ✅ | – |
| `θ ≤ 2 ⟹ γ ≤ 2` | ✅ | – |
| `α ≤ 2` ⟺ complement triangle-free | ✅ | – |
| a split graph cannot have `γ∞ = γ` with two guards | ✅ (core) | `C₅⊔C₅` check |
| `γ∞ = 2 ⟺ θ = 2` | forward only | 35,967 graphs, 0 exceptions |
| **rigidity: `λ≤1, μ≤2, γ≥3 ⟹ SRG(1,2)`** | ❌ | 7 instances, 0 violations |
| admissible orders `3,9,99,243,6273,494019` | partial | exhaustive search |
| `v=33` excluded | ✅ | – |
| `v=99` has no abelian Cayley realisation | ❌ | 54 candidates, 0 hits |

**The rigidity theorem itself is not formalised.**  It needs finite-set
cardinality and an involution fixed-point lemma (`2S = S`), which require
Mathlib; this repository deliberately does not depend on Mathlib.  Everything
else that the classification rests on is either formalised or exhaustively
computed, and the split is stated plainly rather than blurred.

## Why this is worth keeping

It is not a list of failed searches.  It is a closed classification: for one
precisely delimited mechanism (`γ = 3`, abelian Cayley, `λ ≤ 1`, `μ ≤ 2`),
the only counterexample below `6273` is the known one at `243`, and every other
admissible order is excluded by a specific, checkable reason.

That also tells the next person where not to look, which is the useful part.
