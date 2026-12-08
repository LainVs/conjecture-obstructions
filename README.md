# conjecture-obstructions

**Obstruction lemmas for open conjectures — stated precisely, machine-checked, and honest about what they do not prove.**

This repository does **not** claim to settle any conjecture.

It collects a different kind of result: the **necessary condition** that any proof or refutation of a conjecture must get past. Each entry is a small, self-contained theorem that says *"if a counterexample exists, then it must have structure X"* — or *"if the conjecture holds, it must be for reason Y"*.

The value of such a lemma is that it **shrinks the search space** and makes its own failure mode explicit. That is what distinguishes it from an unverified claim, and also from a formalization of something already known.

**Sibling repository:** [open-conjectures-lean4](https://github.com/LainVs/open-conjectures-lean4) holds self-contained formalizations of structural reductions and sharpness results across several conjectures (graph theory, number theory, combinatorial games, quantum information). This repository holds the narrower, harder case: results aimed at a single open problem's *live frontier*, where the honest question is not "can it be formalized" but "does this step actually move the boundary".

---

## Why this category exists

The ecosystem already has excellent coverage of two kinds of output:

- **Formalizing known theorems** — engineering value, no new mathematics.
- **Refuting stale conjectures** — genuine discoveries, but rare and high-variance.

Between them sits something most people skip: the **partial structural result**. It is not glamorous, it rarely makes headlines, and it is easy to overstate. So this repository commits to a specific discipline:

1. Every entry states the **current status of the source problem**, with a **date**.
2. Every entry states **what it does not prove**, in the module it proves it in — not only in the README.
3. Every theorem ships with a `#print axioms` line, so the trust base is visible.
4. **Nothing depends on Mathlib.** Each file compiles on its own in a few seconds.

Point 4 is a practical constraint, not a virtue. It means these files are cheap to audit and cheap to reproduce — and it also means they cannot express results that need a real library. Most of them will need to graduate into Mathlib eventually.

---

## Entries

### 1. Erdős Problem #881 — multiplicity-2 pinning obstruction

| | |
|---|---|
| Source | [erdosproblems.com/881](https://www.erdosproblems.com/881) |
| Status checked | **2026-12-08** |
| File | [`ConjectureObstructions/Erdos881.lean`](ConjectureObstructions/Erdos881.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound` |
| Lines | 240 |

**The problem.** If `A` is a minimal additive basis of order `k`, and `B ⊆ A` is infinite, must `A \ B` be a basis of order `k+1`?

**Current status of the problem** (verified, not assumed):

| Orders | Answer | Who / when |
|---|---|---|
| `k = 1` | yes (immediate) | — |
| `k = 2` | yes | Bruce Lee, Lean, 2026-11-08 — [FC PR #7858](https://github.com/google-deepmind/formal-conjectures/pull/7858) |
| `k = 17` | **no** | Guillabert–Camelo, [arXiv:2612.07791](https://arxiv.org/abs/2612.07791), 2026-12-04 |
| `k ≥ 18` | **no** | Corollary 1.3, dilation `{u} ∪ m·A`, 2026-12-07 |
| **`3 ≤ k ≤ 16`** | **open** | — |

> A note on dates, because it matters: the paper's first version said `3 ≤ k ≤ 12` remained open. After the `k ≥ 18` extension landed on 2026-12-07, the open range became **`3 ≤ k ≤ 16`**. Any planning based on the earlier range is out of date.

**What our theorem says.** Let `A` be an asymptotic basis of order `k` with `0 ∈ A`, and let `B ⊆ A` be infinite and *2-decomposable*, i.e. `B ⊆ (A \ B) + (A \ B)`. Then there are infinitely many `n` that both admit a `k`-representation and satisfy: **every** `k`-representation of `n` uses at least two positions from `B`.

```lean
theorem erdos881_counterexample_obstruction
    {A B : Nat → Prop} {k : Nat}
    (hA0 : A 0)
    (hce : Erdos881Counterexample A k)
    (hsub : ∀ x, B x → A x)
    (hinf : IsInfinite B)
    (hdecomp : TwoDecomposableIn B (SetDiff A B)) :
    IsInfinite (fun n => HasExactRep A k n ∧ PinnedWithMultGe2 A B k n)
```

**What it does not prove.** It does not settle any order. In particular:

- It does not use the minimality of `A`. This is checked, not guessed: the hypothesis `hce.1.2` is never called in the proof, so the statement actually holds for any order-`k` asymptotic basis satisfying the deletion condition.
- It does not show that a minimal basis must have an infinite 2-decomposable subset. That is the pre-condition `hdecomp`, assumed rather than derived.
- Coupling minimality into this obstruction is the step that would actually matter, and it is not done here.

**Why mention that limitation at all?** Because a structural lemma whose hypothesis is never used is exactly the kind of result that looks stronger than it is. The honest response is to say so in the file header, which it does.

**Related work.** The `k = 17` construction, its Lean development, and the `k ≥ 18` extension are by Guillabert & Camelo: [arXiv:2612.07791](https://arxiv.org/abs/2612.07791), code at [max-otc/crx-erdos-881](https://github.com/max-otc/crx-erdos-881) (Mathlib-based, registered on Palomar as `PALOMAR-2026-12-03-000121`, Formal Conjectures PR #9223). Our lemma takes their negative answer as the ambient assumption; it is not an alternative to it.

---

### 2. Erdős Problem #881 — general dilation lifting theorem

| | |
|---|---|
| Source | [erdosproblems.com/881](https://www.erdosproblems.com/881) |
| Status checked | **2026-12-08** |
| File | [`ConjectureObstructions/Erdos881Dilation.lean`](ConjectureObstructions/Erdos881Dilation.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound` (the minimality core needs only `propext`, `Quot.sound`) |
| Lines | 315 |

**The statement.** Let `A` be a counterexample at order `k` with `0 ∈ A`. For any `d ≥ k+1`, set `m = d+1` and

```
A' = {1} ∪ { m·a | a ∈ A }.
```

Then `A'` is **both** a minimal asymptotic basis of order `k+d` **and** a counterexample at order `k+d`. Consequently any counterexample at order `k` propagates to every order `k' ≥ 2k+1`.

```lean
theorem erdos881_dilation_lift {A : Nat → Prop} {k d : Nat}
    (hA0 : A 0) (hd : k + 1 ≤ d) (hce : Erdos881Counterexample A k) :
    Erdos881Counterexample (Dilated A (d + 1)) (k + d)
```

**Why this is not entry 1.** Entry 1 proves an obstruction and never uses minimality — a limitation stated in its own file header. This entry **uses minimality substantively**: proving `dilated_isMinimalAsympBasis` requires calling `hmin.2 a hAa` and reducing the deletion of `(d+1)·a` from `A'` to the deletion of `a` from `A`. That is the coupling entry 1 was missing.

**What it does not claim.** It does **not** narrow `3 ≤ k ≤ 16`. It says nothing about whether any order in that range has a counterexample. It is a *propagation* result: it makes a future counterexample travel upward.

**The deliberate cost.** Guillabert–Camelo's Corollary 1.3 propagates the order-17 example to every `k ≥ 18`, but it is a paper proof (Lean covers only `k = 17`) and it inspects the internal structure of the seed. This theorem is **black-box** — it accepts any seed counterexample — and pays for that generality by reaching only `k' ≥ 2k+1` instead of `k' ≥ k+1`. The tradeoff is the point: a reusable lifting lemma rather than a one-off extension.

**Verification note.** Both files compile standalone in a few seconds and were independently checked by compiling outside the authoring environment. The minimality core (`dilated_isMinimalAsympBasis`) depends on only `propext` and `Quot.sound` — it is fully constructive, without `Classical.choice`.


---

### 3. Eternal domination γ–θ conjecture — abelian Cayley rigidity

| | |
|---|---|
| Source | [arXiv:2609.11500](https://arxiv.org/abs/2609.11500) |
| Status checked | **2026-12-08** |
| Files | [`GammaThetaRigidity.lean`](ConjectureObstructions/GammaThetaRigidity.lean), [`GammaThetaParams.lean`](ConjectureObstructions/GammaThetaParams.lean) |
| Axioms | `propext`, `Quot.sound` (`Classical.choice` only in Lemma A) |
| Lines | 125 + 140 |

**The conjecture.** For every graph `G`, if `γ(G) = γ∞(G)` then `γ(G) = θ(G)`.

Because `γ ≤ α ≤ γ∞ ≤ θ` (Burger et al.), any counterexample satisfies `γ = α = γ∞ < θ`.

**Current status of the problem.**

| | |
|---|---|
| perfect graphs, triangle-free, `Δ ≤ 3`, planar | **true** (Taletskii, [arXiv:2412.20120](https://arxiv.org/abs/2412.20120)) |
| general graphs | **false** — 243 vertices (Adamczewski–Klostermeyer, 2026-09-10) |
| smallest counterexample | **open** — the authors' own question |

The known counterexample is `G = Ḣ` where `H` is the Berlekamp–van Lint–Seidel graph `SRG(243,22,1,2)`, built from the ternary Golay code, with `γ(G) = γ∞(G) = 3 < θ(G)`.

**What we prove.** Lemma A: for any graph `H`, a pair `{a,b}` dominates `Ḣ` if and only if `a` and `b` have **no** common neighbour in `H`.

```lean
theorem pair_dominates_compl_iff (G : Graph V) (a b : V) :
    (G.compl).Dominates (fun x => x = a ∨ x = b) ↔
      ¬ ∃ w : V, G.adj a w ∧ G.adj b w
```

From it, the arithmetic core of a rigidity result: if a counterexample's complement is an **abelian Cayley** graph and has `γ ≥ 3`, then that complement must be `SRG(v,k,1,2)`; and below 243 vertices the only admissible orders are `3, 9, 33, 99`, of which `33` fails the eigenvalue-multiplicity integrality condition.

```lean
theorem first_open_candidate (t v : Nat) (hv : twoVOfT t = 2 * v)
    (hlt : v < 243) (h33 : v ≠ 33) (h3 : v ≠ 3) (h9 : v ≠ 9) :
    v = 99
```

**Why this shrinks the search.** `SRG(99,14,1,2)` is **Conway's 99-graph problem**, open since Conway offered $1000 for it. So the abelian Cayley route to a smaller counterexample has exactly one undecided target below 243, and it is a famous open problem in its own right.

**What it does not prove.** This is the important part.

- It does **not** find a smaller counterexample.
- It does **not** settle Conway's problem. In fact `SRG(99,14,1,2)` has **no abelian Cayley realisation** — all abelian groups of order 99 (`Z₉×Z₁₁`, `Z₃×Z₃×Z₁₁`) were enumerated with `2S = S`, and all 54 candidate connection sets fail `λ = 1, μ = 2`. So if Conway's graph exists it is outside this theorem's scope.
- The full rigidity theorem (the involution / `2S = S` step) was, at the time this
  entry was written, only verified computationally. It has since been formalised in
  the sibling repository [`rigidity-lean`](https://github.com/LainVs/rigidity-lean),
  which depends on Mathlib — so the no-Mathlib discipline of *this* repository is
  preserved while the gap is closed elsewhere. See also the provenance note below.

**Provenance of the rigidity theorem.** The rigidity argument (`λ ≤ 1`, `μ ≤ 2`,
pair-common-neighbour `⟹ SRG(v,k,1,2)`) is **not our discovery** — it is the
local-parameter rigidity step from Petro–Phillips
([arXiv:2502.17845](https://arxiv.org/abs/2502.17845)) and the 243-vertex paper
([arXiv:2609.11500](https://arxiv.org/abs/2609.11500)). What lives here is the
*original* part: the `γ ≥ 3 ⟺ pair-common-neighbour` equivalence (Lemma A,
`GammaThetaRigidity.lean`), the admissible-order arithmetic and the `v = 33`
eigenvalue integrality exclusion, and the exhaustive negative results
(`v = 99` has no abelian Cayley realisation; `γ = 2` is impossible). The rigidity
theorem itself is only *consumed*, not claimed, here — which is exactly why it was
moved to a separate Mathlib repo rather than resting against rule 4 below.

**Verification performed.**

| claim | method | result |
|---|---|---|
| Lemma A | 300 random graphs, every pair | 0 mismatches |
| rigidity `λ≤1, μ≤2, γ≥3 ⟹ SRG(1,2)` | all abelian Cayley graphs, order ≤ 26 | 7 instances, 0 violations |
| admissible orders | exhaustive integer search | `3, 9, 99, 243, 6273, 494019` — matches Petro–Phillips ([arXiv:2502.17845](https://arxiv.org/abs/2502.17845)) and Baker ([arXiv:2610.22299](https://arxiv.org/abs/2610.22299)) |
| `v = 33` excluded | multiplicity integrality | `−16/5 ∉ ℤ` |
| `v = 99` has no abelian Cayley realisation | all abelian groups, `2S = S` | 54 candidates, 0 realisations |
| circulants `n = 4..32` | exact `γ, α, θ, γ∞` | 359 graphs, 0 counterexamples |

Scripts live in `search/` of the authoring workspace and are reproduced in `docs/` of the project; the Lean side is self-contained.

**A correction worth recording.** An earlier draft of our notes claimed the 243-vertex paper proves `γ∞(G) = 3` via a three-case structural argument using a "parallelogram identity" `c = p + q − r`. That is **not in the paper**. The paper verifies `γ∞(G) = 3` by exhaustively checking all `1,987,821` dominating triples, and gets `θ(G) ≥ 5` from the Delsarte–Hoffman bound. The structural argument is ours, reconstructed later; it is not a citation.

**Two further exclusions (added 2026-12-08).**

*`γ = 2` is impossible.* For any graph `G`,

```
γ∞(G) = 2   ⟺   θ(G) = 2.
```

A counterexample needs `γ = γ∞ < θ`, and `γ∞ = 2` forces `θ = 2`, so no counterexample can have `γ = 2`. The forward direction (`θ ≤ 2 ⟹ γ ≤ 2`) is formalised in [`GammaThetaGammaTwo.lean`](ConjectureObstructions/GammaThetaGammaTwo.lean): if the vertices split into two cliques, some pair dominates. The equivalence itself is checked on all graphs of order ≤ 6 (32,767 of them) plus 1,200 random graphs of order 7–9 — 35,067 graphs, zero exceptions.

*The commutativity hypothesis is doing real work.* The abelian rigidity argument completes a `Q₃ − v` configuration via `(r + s₁) + s₃ = (r + s₃) + s₁`, which is exactly commutativity. On `D₁₄` with `S = {τ, τρ, τρ², τρ⁴}` — where `{0,1,2,4}` is a `(7,4,2)` difference set, so `H = Cay(D₁₄,S)` is 4-regular with `λ = 0`, `μ = 2` — the triple `{ρ, ρ², ρ⁶}` dominates the complement, and attacking the identity admits three legal moves, **all of which fail**. So `λ ≤ 1, μ ≤ 2` alone does not give the closure; see [`GammaThetaD14.lean`](ConjectureObstructions/GammaThetaD14.lean). That graph is not a counterexample (`γ = α = θ = 2`); its role is to separate the hypotheses.

The general duality behind both is [`GammaThetaDuality.lean`](ConjectureObstructions/GammaThetaDuality.lean): a list `l` fails to dominate the complement iff `l` has a common neighbour. The two-element case is Lemma A; the proof is uniform in list length, so the same statement covers `γ = 3` (pairs) and `γ ≥ 4` (triples).

**Search status.** With the corrected scan driver (`search/search_correct.py`, which computes every quantity on the graph under study):

| group | order | graphs tested | `γ < θ` | counterexamples |
|---|---|---|---|---|
| D₁₀ | 10 | 229 | 173 | 0 |
| D₁₂ | 12 | 880 | 623 | 0 |
| A₄ | 12 | 220 | 205 | 0 |
| D₁₄ | 14 | in progress | | 0 so far |

D₁₀ lies inside Virgile's exhaustive range `n ≤ 11`, so zero there is expected. D₁₂ and D₁₄ do not.

---

## Reproducing

```bash
git clone https://github.com/LainVs/conjecture-obstructions.git
cd conjecture-obstructions
lake build
```

Each file also compiles standalone and fast:

```bash
lake env lean ConjectureObstructions/Erdos881.lean
```

Audit:

```bash
echo '#print axioms ConjectureObstructions.Erdos881.erdos881_counterexample_obstruction' \
  | lake env lean --stdin
```

Expected: `[propext, Classical.choice, Quot.sound]`. No `sorry`, no `native_decide`, no custom `axiom`, anywhere in the repository.

---

## Contribution rule

Before anything lands here:

1. The source problem must be **open**, and you must say **when you checked** and **what the current best result is**.
2. The statement must be **falsifiable** — say what kind of object would refute it.
3. The Lean file must state its own limitations **in the file**, next to the theorem.
4. If the theorem is only a restatement of a known result, it does not belong here.

A result that shrinks a search space by a factor is worth more than one that reads impressively and proves nothing new. Entries that turn out to be weaker than claimed will be corrected in the commit history rather than quietly deleted.

---

## License

Apache-2.0.
