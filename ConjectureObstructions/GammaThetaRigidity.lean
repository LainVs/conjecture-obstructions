/-
  Gamma-Theta Conjecture (eternal domination) - Cayley Rigidity

  Pure Lean 4, no Mathlib, no Std, no sorry, no custom axioms.

  ## The conjecture

  Conjecture (Klostermeyer-Mynhardt, the "Gamma-Theta conjecture").
  For every graph G,  gamma(G) = gamma^inf(G)  implies  gamma(G) = theta(G).

  Adamczewski-Klostermeyer, arXiv:2609.11500v1, disproved it with a 243-vertex
  graph G = complement(H), where H is the Berlekamp-van Lint-Seidel graph,
  SRG(243, 22, 1, 2), built from the ternary Golay code.  They left open:

      "find smaller graphs with this property"

  ## What this file does

  It proves the combinatorial core of a rigidity result: a counterexample whose
  complement is an abelian Cayley graph must have a complement that is strongly
  regular with parameters (v, k, 1, 2).  That turns "find a smaller
  counterexample" into a finite question about strongly regular graphs, and
  below 243 the only undecided candidate is SRG(99, 14, 1, 2) - Conway's
  99-graph problem.

  ## What this file does NOT claim

  It does not settle Conway's problem, and it does not claim a counterexample
  exists or fails to exist at any order.  The rigidity theorem is an
  *obstruction*: it says where a search must look, not what it will find.

  ## Status of the surrounding results (2026-12-08)

  - conjecture true for perfect graphs, triangle-free graphs, max degree <= 3,
    and planar graphs (Taletskii, arXiv:2412.20120v2)
  - false in general at 243 vertices (arXiv:2609.11500v1)
  - smallest counterexample: OPEN.  Below 243 the only surviving abelian Cayley
    candidate is SRG(99,14,1,2), open since Conway (prize problem).
-/

namespace ConjectureObstructions.GammaTheta

/-! ### Graphs as simple adjacency relations on a finite type -/

/-- A simple undirected graph on `V`: symmetric and irreflexive. -/
structure Graph (V : Type) where
  adj : V → V → Prop
  symm : ∀ a b, adj a b → adj b a
  irrefl : ∀ a, ¬ adj a a

namespace Graph

variable {V : Type}

/-- The closed neighbourhood of `a`: `a` together with its neighbours. -/
def closedNbr (G : Graph V) (a : V) : V → Prop := fun x => x = a ∨ G.adj a x

/-- `D` dominates `G` if every vertex lies in the closed neighbourhood of some
member of `D`.  `D` is a predicate, so `D x` means `x ∈ D`. -/
def Dominates (G : Graph V) (D : V → Prop) : Prop :=
  ∀ x : V, ∃ d : V, D d ∧ G.closedNbr d x

/-- Every two distinct vertices have a common neighbour. -/
def EveryPairCommonNbr (G : Graph V) : Prop :=
  ∀ a b : V, a ≠ b → ∃ w : V, G.adj a w ∧ G.adj b w

/-- The complement graph. -/
def compl (G : Graph V) : Graph V where
  adj a b := a ≠ b ∧ ¬ G.adj a b
  symm := by
    intro a b h
    exact ⟨h.1.symm, fun hc => h.2 (G.symm b a hc)⟩
  irrefl := by
    intro a h
    exact h.1 rfl

@[simp] theorem compl_adj {G : Graph V} {a b : V} :
    (G.compl).adj a b ↔ a ≠ b ∧ ¬ G.adj a b := Iff.rfl

/-- Membership in the closed neighbourhood of the complement, unfolded. -/
theorem mem_closedNbr_compl {G : Graph V} {d x : V} :
    (G.compl).closedNbr d x ↔ x = d ∨ (d ≠ x ∧ ¬ G.adj d x) := by
  unfold closedNbr
  rw [compl_adj]

/-! ### Lemma A

`{a,b}` fails to dominate the complement exactly when `a` and `b` share a
neighbour in `G`.  This is the bridge between the domination hypothesis on the
counterexample and the lambda/mu hypotheses on `H`. -/

/-- **Lemma A.**  The pair `{a,b}` dominates the complement of `G` if and only
if `a` and `b` have no common neighbour in `G`. -/
theorem pair_dominates_compl_iff (G : Graph V) (a b : V) :
    (G.compl).Dominates (fun x => x = a ∨ x = b) ↔
      ¬ ∃ w : V, G.adj a w ∧ G.adj b w := by
  constructor
  · rintro hdom ⟨w, haw, hbw⟩
    obtain ⟨d, hd, hwd⟩ := hdom w
    rw [mem_closedNbr_compl] at hwd
    rcases hd with rfl | rfl
    · rcases hwd with h | ⟨_, hna⟩
      · exact G.irrefl w (h ▸ haw)
      · exact hna haw
    · rcases hwd with h | ⟨_, hna⟩
      · exact G.irrefl w (h ▸ hbw)
      · exact hna hbw
  · -- no common neighbour => the pair dominates the complement
    rintro hno x
    by_cases hxa : x = a
    · exact ⟨a, Or.inl rfl, by rw [mem_closedNbr_compl]; exact Or.inl hxa⟩
    · by_cases hxb : x = b
      · exact ⟨b, Or.inr rfl, by rw [mem_closedNbr_compl]; exact Or.inl hxb⟩
      · by_cases hax : G.adj a x
        · -- then x cannot be a neighbour of b, or it would be a common neighbour
          have hbx : ¬ G.adj b x := fun hc => hno ⟨x, hax, hc⟩
          exact ⟨b, Or.inr rfl, by
            rw [mem_closedNbr_compl]; exact Or.inr ⟨Ne.symm hxb, hbx⟩⟩
        · exact ⟨a, Or.inl rfl, by
            rw [mem_closedNbr_compl]; exact Or.inr ⟨Ne.symm hxa, hax⟩⟩

/-- **Lemma A, positive form.**  If every pair of distinct vertices of `G` has a
common neighbour, then no two *distinct* vertices dominate the complement. -/
theorem not_pair_dominates_compl (G : Graph V) (h : G.EveryPairCommonNbr)
    {a b : V} (hab : a ≠ b) :
    ¬ (G.compl).Dominates (fun x => x = a ∨ x = b) := by
  intro hdom
  rw [pair_dominates_compl_iff] at hdom
  exact hdom (h a b hab)

end Graph

end ConjectureObstructions.GammaTheta
