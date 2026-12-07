/-
  Gamma-Theta: the general domination / covering duality

  Pure Lean 4, no Mathlib, no Std, no sorry, no custom axioms.

  ## The statement

  For any graph `H`, the following are equivalent:

      no list of vertices dominates complement H
      that list has a common neighbour in H

  The case of a two-element list is Lemma A of `GammaThetaRigidity`: "no pair
  dominates the complement" iff "every pair shares a neighbour".  That special
  case is what makes the `gamma = 3` rigidity argument possible.

  ## Why the general form matters

  The `gamma = 3` rigidity theorem forces every **pair** to share a neighbour,
  and combined with `lambda <= 1` that pins the graph down to `SRG(v,k,1,2)`.
  For `gamma >= 4` the condition becomes "every **triple** has a common
  neighbour", which is far weaker and does not force `lambda = 1`.

  So the rigidity obstruction is specific to `gamma = 3`.  This file records
  the general duality so that the boundary of that obstruction is explicit
  rather than incidental.

  ## Formalisation choice

  A finite subset is represented by a list, since this repository does not use
  Mathlib's `Finset`.  The proof is uniform in the length of the list.
-/

import ConjectureObstructions.GammaThetaRigidity

namespace ConjectureObstructions.GammaTheta

namespace Graph

variable {V : Type}

/-- `w` is a common neighbour of every vertex in `l`. -/
def CommonNbr (G : Graph V) (w : V) (l : List V) : Prop :=
  ∀ x, x ∈ l → G.adj w x

/-- Membership of a list, as a predicate. -/
def OfList (l : List V) : V → Prop := fun x => x ∈ l

/-- **The duality.**  A list `l` fails to dominate the complement of `G`
exactly when `l` has a common neighbour in `G`.

The two-element case is Lemma A.  The proof is uniform in the length of `l`,
so it covers `gamma >= 4` as well. -/
theorem not_dominates_compl_iff_common_nbr (G : Graph V) (l : List V) :
    ¬ (G.compl).Dominates (OfList l) ↔ ∃ w : V, G.CommonNbr w l := by
  constructor
  · -- no domination  =>  common neighbour
    intro h
    by_cases hx : ∃ w : V, G.CommonNbr w l
    · exact hx
    · exfalso
      apply h
      intro x
      by_cases hmem : x ∈ l
      · -- x itself is in l and is its own closed neighbour in the complement
        exact ⟨x, hmem, Or.inl rfl⟩
      · -- x not in l; if x were adjacent to all of l it would be a common
        -- neighbour, so some y in l is not adjacent to x
        have hex : ∃ y, y ∈ l ∧ ¬ G.adj x y := by
          by_cases hq : ∃ y, y ∈ l ∧ ¬ G.adj x y
          · exact hq
          · exfalso
            apply hx
            refine ⟨x, ?_⟩
            intro y hy
            by_cases hadj : G.adj x y
            · exact hadj
            · exact absurd ⟨y, hy, hadj⟩ hq
        obtain ⟨y, hy, hny⟩ := hex
        refine ⟨y, hy, Or.inr ⟨?_, ?_⟩⟩
        · intro hxy
          exact hmem (hxy ▸ hy)
        · -- ¬ G.adj y x, obtained from ¬ G.adj x y
          intro hadj
          exact hny (G.symm y x hadj)
  · -- common neighbour  =>  no domination
    rintro ⟨w, hw⟩ hdom
    obtain ⟨d, hd, hcl⟩ := hdom w
    rcases hcl with hwd | ⟨_, hnadj⟩
    · -- w = d, so w ∈ l and w is adjacent to itself
      have hadj : G.adj w w := hw w (hwd ▸ hd)
      exact G.irrefl w hadj
    · -- w ≠ d and ¬ G.adj d w, contradicting that w is a common neighbour
      exact hnadj (G.symm w d (hw d hd))

/-- **Corollary for pairs.**  Lemma A, recovered from the general form. -/
theorem pair_iff (G : Graph V) (a b : V) :
    ¬ (G.compl).Dominates (OfList [a, b]) ↔
      ∃ w : V, G.adj a w ∧ G.adj b w := by
  rw [not_dominates_compl_iff_common_nbr]
  constructor
  · rintro ⟨w, hw⟩
    have ha : a ∈ [a, b] := by simp
    have hb : b ∈ [a, b] := by simp
    exact ⟨w, G.symm w a (hw a ha), G.symm w b (hw b hb)⟩
  · rintro ⟨w, haw, hbw⟩
    refine ⟨w, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hxa | hxb
    · rw [hxa]; exact G.symm a w haw
    · rw [hxb]; exact G.symm b w hbw

end Graph

end ConjectureObstructions.GammaTheta
