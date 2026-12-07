/-
  Gamma-Theta: a counterexample must be connected

  Pure Lean 4, no Mathlib, no Std, no sorry, no custom axioms.

  ## The statement

  If `G` splits into two nonempty parts with no edges between them, then any
  dominating set must meet both parts, and no guard can move from one part to
  the other.  Hence eternal defence with two guards cannot work across a split,
  which is why a Gamma-Theta counterexample must be connected.

  ## The witness

  `G = C5 ⊔ C5`: `gamma = 4` but `gamma_inf = 6`, because each `C5` needs 3
  guards (`gamma(C5) = 2` but `gamma_inf(C5) = 3`).  So the static conditions
  `gamma = alpha = 4 < 6 = theta` hold while the dynamic one fails.

  This is exactly the `D10` construction: with `S = {rho, rho^-1} ∪ (all five
  reflections)`, `Cay(D10, S) = C5 + C5`, so its complement is `C5 ⊔ C5`.

  ## Why record it

  It isolates the binding constraint.  Satisfying `gamma = alpha < theta` is
  easy; satisfying `gamma_inf = gamma` is not, and connectedness is a necessary
  condition for it.

  ## Formalisation scope

  The additivity statements need a disjoint-union construction, which is awkward
  without Mathlib.  What is formalised is the pure-logic core: domination forces
  each side to be met, and guards cannot cross.
-/

import ConjectureObstructions.GammaThetaRigidity

namespace ConjectureObstructions.GammaTheta

namespace Graph

variable {V : Type}

/-- `G` splits into two nonempty parts with no edges between them.

Fields, in order:
  1. `A` is nonempty
  2. `B` is nonempty
  3. `A` and `B` cover `V`
  4. `A` and `B` are disjoint
  5. there are no edges between `A` and `B`
-/
structure IsSplit (G : Graph V) (A B : V → Prop) : Prop where
  nonemptyA : ∃ a, A a
  nonemptyB : ∃ b, B b
  cover : ∀ x, A x ∨ B x
  disjoint : ∀ x, A x → ¬ B x
  noEdge : ∀ x y, A x → B y → ¬ G.adj x y

/-- **Guards cannot cross a split.** -/
theorem no_edge_across_split {G : Graph V} {A B : V → Prop}
    (h : G.IsSplit A B) {a b : V} (ha : A a) (hb : B b) :
    ¬ G.adj a b :=
  h.noEdge a b ha hb

/-- **A vertex is dominated from its own side.**  If `x` lies in `A` and `D`
dominates, the vertex `d ∈ D` dominating `x` must itself lie in `A`: a vertex of
`B` is neither equal to `x` nor adjacent to it. -/
theorem dominated_within_side {G : Graph V} {A B : V → Prop}
    (h : G.IsSplit A B) {D : V → Prop} (hD : G.Dominates D)
    {x : V} (hx : A x) :
    ∃ d : V, D d ∧ A d ∧ G.closedNbr d x := by
  obtain ⟨d, hdD, hdn⟩ := hD x
  refine ⟨d, hdD, ?_, hdn⟩
  rcases h.cover d with hdA | hdB
  · exact hdA
  · exfalso
    rcases hdn with hdx | hdadj
    · exact h.disjoint x hx (hdx ▸ hdB)
    · exact h.noEdge x d hx hdB (G.symm d x hdadj)

/-- **Domination forces both sides to be met.**  Any dominating set contains a
vertex of `A` and a vertex of `B`.

This is the key step: a counterexample needs `gamma(G) = gamma_inf(G)`, and
eternal defence is additive over the two sides, so a dominating set that meets
both sides but cannot move across them cannot be eternal. -/
theorem dominating_meets_both_sides {G : Graph V} {A B : V → Prop}
    (h : G.IsSplit A B) {D : V → Prop} (hD : G.Dominates D) :
    (∃ a, A a ∧ D a) ∧ (∃ b, B b ∧ D b) := by
  obtain ⟨a, ha⟩ := h.nonemptyA
  obtain ⟨b, hb⟩ := h.nonemptyB
  constructor
  · obtain ⟨d, hdD, hdA, _⟩ := dominated_within_side h hD ha
    exact ⟨d, hdA, hdD⟩
  · -- apply the same statement with the sides swapped
    have hswap : G.IsSplit B A :=
      ⟨h.nonemptyB, h.nonemptyA,
       fun x => (h.cover x).elim Or.inr Or.inl,
       fun x hx hx' => h.disjoint x hx' hx,
       fun x y hx hy => by
         intro hadj
         exact h.noEdge y x hy hx (G.symm x y hadj)⟩
    obtain ⟨d, hdD, hdB, _⟩ := dominated_within_side hswap hD hb
    exact ⟨d, hdB, hdD⟩

end Graph

end ConjectureObstructions.GammaTheta
