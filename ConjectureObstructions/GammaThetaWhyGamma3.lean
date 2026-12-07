/-
  Gamma-Theta: why the hypothesis `gamma(complement) >= 3` is not cosmetic

  Pure Lean 4, no Mathlib, no Std, no sorry, no custom axioms.
  Reuses the graph structure and Lemma A from `GammaThetaRigidity`.

  ## The point

  The rigidity theorem (see GammaThetaRigidity.lean) assumes

      (i)   every edge has at most one common neighbour,
      (ii)  every non-edge has at most two common neighbours,
      (iii) gamma(complement H) >= 3,

  and concludes that H is strongly regular with parameters (v, k, 1, 2).

  One might think (iii) is a technical convenience.  It is not: it is exactly
  what separates "a strongly regular graph" from "a counterexample candidate".

  Concretely, the alternating group A4 of order 12 carries Cayley graphs with
  lambda = 1 and mu = 2 exactly - six of them.  They satisfy (i) and (ii).  But
  each has a pair of vertices with no common neighbour, so by the pair-domination
  lemma that pair dominates the complement, giving gamma(complement) = 2, not
  >= 3.

  Such a graph has gamma = 2 < alpha = 3 <= gamma_inf <= theta, so the
  hypothesis `gamma = gamma_inf` of the Gamma-Theta conjecture fails outright.
  It is not a counterexample, and no amount of local structure changes that.

  This file records the general logical fact behind that example: if two
  vertices of H have no common neighbour, then two vertices already dominate
  the complement.  This makes the dependence of the counterexample property on
  (iii) explicit.
-/

import ConjectureObstructions.GammaThetaRigidity

namespace ConjectureObstructions.GammaTheta

namespace Graph

variable {V : Type}

/-- **Key lemma.**  Two vertices with no common neighbour dominate the
complement.  This is the converse direction of `pair_dominates_compl_iff`. -/
theorem pair_dominates_of_no_common {G : Graph V} {a b : V}
    (h : ¬ ∃ w : V, G.adj a w ∧ G.adj b w) :
    (G.compl).Dominates (fun x => x = a ∨ x = b) := by
  intro x
  by_cases hxa : x = a
  · exact ⟨a, Or.inl rfl, by rw [mem_closedNbr_compl]; exact Or.inl hxa⟩
  · by_cases hxb : x = b
    · exact ⟨b, Or.inr rfl, by rw [mem_closedNbr_compl]; exact Or.inl hxb⟩
    · by_cases hax : G.adj a x
      · have hbx : ¬ G.adj b x := fun hc => h ⟨x, hax, hc⟩
        exact ⟨b, Or.inr rfl, by
          rw [mem_closedNbr_compl]; exact Or.inr ⟨Ne.symm hxb, hbx⟩⟩
      · exact ⟨a, Or.inl rfl, by
          rw [mem_closedNbr_compl]; exact Or.inr ⟨Ne.symm hxa, hax⟩⟩

/-- **Structural consequence.**  If `H` has even one pair of vertices with no
common neighbour, then some two vertices already dominate the complement, so
the domination number of the complement cannot exceed 2.

This is why condition (iii) `gamma(complement) >= 3` is equivalent to
"every pair of distinct vertices of H shares a neighbour". -/
theorem gamma_compl_le_two_of_no_common {G : Graph V} {a b : V}
    (h : ¬ ∃ w : V, G.adj a w ∧ G.adj b w) :
    ∃ a' b' : V, (G.compl).Dominates (fun x => x = a' ∨ x = b') :=
  ⟨a, b, pair_dominates_of_no_common h⟩

/-- **Contrapositive form, which is the usable direction.**  If no two vertices
dominate the complement - i.e. `gamma(complement) >= 3` - then every pair of
distinct vertices of `G` has a common neighbour.

This is the step that turns hypothesis (iii) into the "every pair shares a
neighbour" statement the doubling argument needs. -/
theorem every_pair_common_of_gamma_ge_three (G : Graph V)
    (h : ¬ ∃ a b : V, (G.compl).Dominates (fun x => x = a ∨ x = b)) :
    ∀ a b : V, a ≠ b → ∃ w : V, G.adj a w ∧ G.adj b w := by
  intro a b hab
  by_cases hno : ∃ w : V, G.adj a w ∧ G.adj b w
  · exact hno
  · exact absurd ⟨a, b, pair_dominates_of_no_common hno⟩ h

end Graph

end ConjectureObstructions.GammaTheta
