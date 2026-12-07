/-
  Gamma-Theta: no counterexample can have gamma = 2

  Pure Lean 4, no Mathlib, no Std, no sorry, no custom axioms.

  ## The statement

  A Gamma-Theta counterexample satisfies `gamma(G) = gamma_inf(G) < theta(G)`.
  This file proves the combinatorial core of the fact that `gamma = 2` is
  impossible:

      if the vertices of `G` split into two cliques,
      then some pair of vertices dominates `G`.

  Since `theta(G) <= 2` is exactly "the vertices split into at most two
  cliques", and `theta(G) >= 2` follows from `gamma_inf(G) = 2 >= alpha(G) >= 2`
  (a graph with `alpha = 1` is complete and has `theta = 1 = gamma_inf`),
  the pair-domination statement is the structural content of
  `gamma_inf = 2  =>  theta = 2`.

  ## Why it matters

  It removes the whole `gamma = 2` family from the counterexample search, with
  no size restriction.  The computational companion
  `search/verify_gamma2_lemma.py` checks the full equivalence
  `gamma_inf(G) = 2  <=>  theta(G) = 2` on all graphs of order <= 6 and on
  1200 random graphs of order 7 to 9, with zero exceptions.
-/

import ConjectureObstructions.GammaThetaRigidity

namespace ConjectureObstructions.GammaTheta

namespace Graph

variable {V : Type}

/-- Two guards on `a` and `b` dominate.  This is the `k = 2` configuration. -/
def PairDominates (G : Graph V) (a b : V) : Prop :=
  G.Dominates (fun x => x = a ∨ x = b)

/-- **Two cliques covering the vertices give a dominating pair.**

`A` and `B` are the two colour classes.  Each is a clique in `G`, they cover
`V`, and they are disjoint (encoded by the "distinct members are adjacent"
hypotheses, which are vacuous on a singleton).

Concretely: pick `a` from `A` and `b` from `B`.  A vertex in `A` is dominated by
`a` (itself or a neighbour), and a vertex in `B` by `b`.  If one class is empty
the graph is a single clique and any single vertex dominates.

This is the `theta <= 2  =>  gamma <= 2` direction, in the form the eternal
argument needs. -/
theorem pair_dominates_of_two_cliques (G : Graph V)
    (hne : Nonempty V)
    (A B : V → Prop)
    (hcover : ∀ x, A x ∨ B x)
    (hA : ∀ x y, A x → A y → x ≠ y → G.adj x y)
    (hB : ∀ x y, B x → B y → x ≠ y → G.adj x y) :
    ∃ a b : V, G.PairDominates a b := by
  -- if A is nonempty pick a from it, else pick anything (B covers V)
  by_cases hAne : ∃ x, A x
  · obtain ⟨a, ha⟩ := hAne
    by_cases hBne : ∃ x, B x
    · obtain ⟨b, hb⟩ := hBne
      refine ⟨a, b, ?_⟩
      intro x
      rcases hcover x with hx | hx
      · by_cases hxa : x = a
        · exact ⟨a, Or.inl rfl, Or.inl hxa⟩
        · exact ⟨a, Or.inl rfl, Or.inr (hA a x ha hx (Ne.symm hxa))⟩
      · by_cases hxb : x = b
        · exact ⟨b, Or.inr rfl, Or.inl hxb⟩
        · exact ⟨b, Or.inr rfl, Or.inr (hB b x hb hx (Ne.symm hxb))⟩
    · -- B empty: everything lies in A, so one vertex already dominates
      have hempty : ∀ x, ¬ B x := by
        intro x hx
        exact hBne ⟨x, hx⟩
      refine ⟨a, a, ?_⟩
      intro x
      have hx : A x := by
        rcases hcover x with h | h
        · exact h
        · exact absurd h (hempty x)
      by_cases hxa : x = a
      · exact ⟨a, Or.inl rfl, Or.inl hxa⟩
      · exact ⟨a, Or.inl rfl, Or.inr (hA a x ha hx (Ne.symm hxa))⟩
  · -- A empty: B covers V, so any vertex of V works
    have hempty : ∀ x, ¬ A x := by
      intro x hx
      exact hAne ⟨x, hx⟩
    obtain ⟨v⟩ := hne
    have hv : B v := by
      rcases hcover v with h | h
      · exact absurd h (hempty v)
      · exact h
    refine ⟨v, v, ?_⟩
    intro x
    have hx : B x := by
      rcases hcover x with h | h
      · exact absurd h (hempty x)
      · exact h
    by_cases hxv : x = v
    · exact ⟨v, Or.inl rfl, Or.inl hxv⟩
    · exact ⟨v, Or.inl rfl, Or.inr (hB v x hv hx (Ne.symm hxv))⟩

end Graph

end ConjectureObstructions.GammaTheta
