# Non-abelian Cayley graphs: where the rigidity argument actually needs commutativity

Date: 2026-12-08. Companion to `gamma-theta-rigidity.md`.

## Why this file exists

The abelian rigidity theorem says: if `H = Cay(Γ,S)` is a connected **abelian**
Cayley graph with `λ ≤ 1`, `μ ≤ 2` and `γ(Ḡ) ≥ 3`, then `H` is `SRG(v,k,1,2)`.
Combined with the integrality conditions this leaves only
`v ∈ {3, 9, 99, 243, ...}`, and `SRG(99,14,1,2)` has no abelian Cayley
realisation. So the abelian Cayley route to a smaller counterexample is closed.

The obvious next question: **does commutativity actually matter, or is the
conclusion true for all Cayley graphs?** If the abelian hypothesis is
unnecessary, the obstruction is much stronger. If it is necessary, there
should be a concrete non-abelian graph where the proof fails.

## The step that uses commutativity

In the proof, the `Q₃ − v` configuration is completed by a vertex

```
z = a + s₁
```

whose adjacencies to `a`, `b`, `c` are verified using

```
z − b = (a + s₁) − (r + s₁ + s₃) = a − w_c ∈ S
z − c = (a + s₁) − (r + s₁ + s₂) = a − w_b ∈ S
```

and the second common neighbour of `w_a, w_c` is

```
r + s₁ + s₃.
```

The assertion that this is a common neighbour of `w_a = r+s₁` and `w_c = r+s₃`
uses

```
(r + s₁) + s₃ = r + (s₁ + s₃) = (r + s₃) + s₁ = (r + s₃) + s₁
```

i.e. **`s₁ + s₃ = s₃ + s₁`**. In a non-abelian group this fails, and the
`μ ≤ 2` count does not pin `b = r + s₁ + s₃`.

## What the computation shows

Scanned: all non-abelian groups of order ≤ 20 — `S3`, `D8`, `Q8`, `D10`,
`D12`, `A4`, `D14`, `D16`, `S18`-family (`S3×Z3`), `D20` — over all symmetric
connection sets, checking both each Cayley graph and its complement.

| hypothesis combination | instances found |
|---|---|
| connected, every pair shares a neighbour | 3761 |
| … and `λ ≤ 1`, `μ ≤ 2` | **0** |
| `λ = 1` (each edge exactly one common nbr) | 1084 |
| … and every pair shares a neighbour | **0** |

Two facts stand out.

**1. `λ ≤ 1` alone does not give `2S = S`.** In `S3` all 7 instances with
`λ ≤ 1` violate `2S = S`; the same holds for `D8` (19), `Q8` (3), `D10` (46),
`D12` (118), `D14` (204), `D16` (511), `S3×Z3` (140). So the doubling lemma
genuinely needs something beyond `λ ≤ 1`. Only `A4` has instances with
`λ ≤ 1` and `2S = S` (6 of them), and those are exactly the `SRG(12,4,1,2)`
Cayley graphs on `A4`.

**2. The combination `λ ≤ 1` + "every pair shares a neighbour" never occurs
in a non-abelian Cayley graph of order ≤ 20.** Zero instances out of 3761.

So for order ≤ 20 the rigidity hypotheses are **vacuous** on non-abelian
groups: there is nothing to check. The conclusion is not "true beyond the
abelian case" on the basis of this data — it is simply untested, because the
hypotheses are too strong to be met.

## The A4 case, and why it is not a counterexample

`A4` (order 12) admits six `SRG(12,4,1,2)` Cayley graphs. They satisfy
`λ = 1` and `μ = 2` exactly, so the conclusion of the rigidity theorem holds.
But they are **not** Gamma–Theta counterexamples, because "every pair shares a
neighbour" fails: some pair of vertices has no common neighbour, which by
Lemma A means that pair **does** dominate the complement, so `γ(Ḡ) ≤ 2`.

This is a clean illustration of why condition (iii) `γ(Ḡ) ≥ 3` is not
cosmetic. Without it the conclusion `SRG(v,k,1,2)` is still true here, but the
graph is not a counterexample. The two hypotheses do different jobs:

- `λ ≤ 1`, `μ ≤ 2` shape the local structure (and are what `SRG(1,2)` means);
- `γ(Ḡ) ≥ 3` is what makes the graph a *counterexample candidate* at all.

## What remains open

- Whether the rigidity conclusion holds for non-abelian Cayley graphs of
  order > 20, where the hypotheses might actually be satisfiable.
- Whether a non-abelian Cayley graph can be a Gamma–Theta counterexample at
  all, at any order below 243.
- The main question from the paper — the smallest counterexample — is
  untouched by all of this.

## Reproduction

`search/nonabelian_scan.py` — full scan, exact `γ, α, θ, γ∞`.
`search/where_abelian_fails.py` — the `2S = S` diagnostic.
Groups are built from explicit multiplication tables and self-checked
(identity, inverses, associativity, closure, non-abelianness) before use.
