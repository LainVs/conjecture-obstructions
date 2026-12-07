/-
  Gamma-Theta: the structural meaning of alpha <= 2

  Pure Lean 4, no Mathlib, no Std, no sorry, no custom axioms.

  ## Why this file

  The exclusion of `gamma = 2` rests on two structural facts:

      theta(G) <= 2   =>   gamma(G) <= 2      (GammaThetaGammaTwo.lean)
      gamma_inf(G) = 2  =>  alpha(G) <= 2      (sandwich: alpha <= gamma_inf)
      alpha(G) <= 2 and theta(G) >= 3  =>  gamma_inf(G) >= 3   (odd-cycle walk)

  The first is formalised.  The third is checked computationally
  (`search/verify_gamma2_lemma.py`: 35,067 graphs, zero exceptions).  This file
  formalises the middle translation, which is the part that connects the
  domination language to the colouring language:

      alpha(G) <= 2   <=>   complement(G) is triangle-free.

  That equivalence is what turns "no two vertices are pairwise non-adjacent"
  into "the complement has no K3", and it is the hypothesis the odd-cycle
  argument starts from.

  ## Encoding

  Rather than define the independence number by minimisation, the condition is
  stated directly: no three vertices are pairwise non-adjacent in `G`.
  A three-element witness is a triple `a, b, c` with all three pairs non-edges.
-/

import ConjectureObstructions.GammaThetaRigidity

namespace ConjectureObstructions.GammaTheta

namespace Graph

variable {V : Type}

/-- Three distinct vertices, pairwise non-adjacent in `G`.  This is exactly an
independent set of size 3, i.e. `alpha(G) >= 3`. -/
def HasIndependentTriple (G : Graph V) : Prop :=
  ∃ a b c : V,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ¬ G.adj a b ∧ ¬ G.adj a c ∧ ¬ G.adj b c

/-- Three distinct vertices, pairwise adjacent in `G`.  This is a `K3`. -/
def HasTriangle (G : Graph V) : Prop :=
  ∃ a b c : V,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    G.adj a b ∧ G.adj a c ∧ G.adj b c

/-- **The translation.**  An independent triple in `G` is exactly a triangle in
the complement.  This is the bridge between "`alpha(G) >= 3`" and "`Ḡ` contains
a `K3`", and it is what lets the colouring language be used on the domination
problem. -/
theorem hasIndependentTriple_iff_compl_triangle (G : Graph V) :
    G.HasIndependentTriple ↔ (G.compl).HasTriangle := by
  constructor
  · rintro ⟨a, b, c, hab, hac, hbc, hnab, hnac, hnbc⟩
    refine ⟨a, b, c, hab, hac, hbc, ?_, ?_, ?_⟩
    · exact ⟨hab, hnab⟩
    · exact ⟨hac, hnac⟩
    · exact ⟨hbc, hnbc⟩
  · rintro ⟨a, b, c, hab, hac, hbc, ⟨hab', hnab⟩, ⟨hac', hnac⟩, ⟨hbc', hnbc⟩⟩
    exact ⟨a, b, c, hab, hac, hbc, hnab, hnac, hnbc⟩

/-- **Contrapositive form, which is the usable one.**  `alpha(G) <= 2` - no
independent triple - is exactly "the complement is triangle-free".

This is the hypothesis the odd-cycle argument needs: if in addition
`theta(G) >= 3`, the complement is not bipartite, so it contains an odd cycle,
and the parity walk contradicts eternal defence with two guards. -/
theorem no_independent_triple_iff_no_compl_triangle (G : Graph V) :
    ¬ G.HasIndependentTriple ↔ ¬ (G.compl).HasTriangle := by
  rw [hasIndependentTriple_iff_compl_triangle]

end Graph

end ConjectureObstructions.GammaTheta
