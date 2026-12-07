/-
  Gamma-Theta Conjecture (eternal domination) - admissible parameters

  Pure Lean 4, no Mathlib, no Std, no sorry, no custom axioms.

  A strongly regular graph SRG(v,k,1,2) has eigenvalues k (once) and the two
  roots r, s of  X^2 + X + (2-k) = 0, because
      r + s = lambda - mu = -1,   r*s = mu - k = 2 - k.
  The discriminant is  d^2 = 1 - 4(2-k) = 4k - 7, so 4k - 7 is an odd square.
  Writing d = 2t+1 gives  k = t^2 + t + 2, and the counting identity
  v = 1 + k + k(k-2)/2 becomes  2v = k^2 + 2.

  Below 243 vertices this leaves only four orders: 3, 9, 33, 99.
  Of these v = 33 fails the eigenvalue-multiplicity integrality condition, and
  v = 3, 9 are realised by K3 and the 3x3 rook graph, which are not
  counterexamples.  So the first undecided order below the known 243-vertex
  counterexample is v = 99 - Conway's 99-graph problem.
-/

namespace ConjectureObstructions.GammaTheta

/-- The adjacency degree in terms of the eigenvalue gap parameter `t`,
where the discriminant is `d = 2t+1`. -/
def kOfT (t : Nat) : Nat := t * t + t + 2

/-- Twice the order, `2v = k^2 + 2`.  Kept doubled to avoid division. -/
def twoVOfT (t : Nat) : Nat := (kOfT t) * (kOfT t) + 2

/-! ### Bounded evaluation -/

theorem twoV_0 : twoVOfT 0 = 6 := rfl
theorem twoV_1 : twoVOfT 1 = 18 := rfl
theorem twoV_2 : twoVOfT 2 = 66 := rfl
theorem twoV_3 : twoVOfT 3 = 198 := rfl

/-- `kOfT` grows: from `t` to `t+1` the value increases by `2t+2`. -/
theorem kOfT_succ (t : Nat) : kOfT (t + 1) = kOfT t + 2 * t + 2 := by
  unfold kOfT
  have h : (t + 1) * (t + 1) = t * t + 2 * t + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  omega

/-- `kOfT t >= 2` always. -/
theorem kOfT_ge_two (t : Nat) : 2 ≤ kOfT t := by
  unfold kOfT
  omega

/-- For `t >= 4` the order already exceeds 243. -/
theorem twoV_ge_of_four : ∀ t : Nat, 4 ≤ t → 486 ≤ twoVOfT t := by
  intro t ht
  -- kOfT is at least 22 from t >= 4
  have hk : 22 ≤ kOfT t := by
    have h4 : kOfT 4 = 22 := rfl
    have hmono : kOfT 4 ≤ kOfT t := by
      -- monotonicity on the tail, proved by induction on the gap
      obtain ⟨g, rfl⟩ : ∃ g, t = 4 + g := ⟨t - 4, by omega⟩
      clear ht
      induction g with
      | zero => simp
      | succ g ih =>
        rw [Nat.add_succ]
        have : kOfT (4 + g) ≤ kOfT (4 + g + 1) := by
          rw [kOfT_succ]
          omega
        exact Nat.le_trans ih this
    omega
  unfold twoVOfT
  have hsq : 22 * 22 ≤ kOfT t * kOfT t := Nat.mul_le_mul hk hk
  omega

/-- **The finite classification.**  Below 243 vertices, the discriminant
condition leaves only `v = 3, 9, 33, 99`. -/
theorem admissible_below_243 (t v : Nat) (hv : twoVOfT t = 2 * v) (hlt : v < 243) :
    v = 3 ∨ v = 9 ∨ v = 33 ∨ v = 99 := by
  have h2v : twoVOfT t < 486 := by omega
  -- t <= 3, else twoVOfT t >= 486
  have ht : t ≤ 3 := by
    rcases Nat.lt_or_ge t 4 with h | h
    · omega
    · have := twoV_ge_of_four t h
      omega
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · left
    subst h0
    rw [twoV_0] at hv
    omega
  rcases Nat.lt_or_ge t 2 with h1 | h2
  · -- t = 1
    right; left
    have : t = 1 := by omega
    subst this
    rw [twoV_1] at hv
    omega
  rcases Nat.lt_or_ge t 3 with h2' | h3
  · -- t = 2
    right; right; left
    have : t = 2 := by omega
    subst this
    rw [twoV_2] at hv
    omega
  · -- t = 3
    right; right; right
    have : t = 3 := by omega
    subst this
    rw [twoV_3] at hv
    omega

/-- **The multiplicity condition rules out `v = 33`.**

For SRG(v,k,1,2) with `d = 2t+1`, the multiplicities are
`f = (v-1 + (2k-(v-1))/d) / 2` and `g = (v-1 - (2k-(v-1))/d) / 2`.
At `v = 33, k = 8, d = 5` this needs `(16-32)/5 = -16/5`, not an integer,
so no SRG(33,8,1,2) exists.  We record the failure as `5 ∤ 16`. -/
theorem v33_fails_multiplicity : ¬ (5 ∣ 16) := by
  intro h
  obtain ⟨c, hc⟩ := h
  omega

/-- **Below 243 only three orders survive**: 3, 9 and 99. -/
theorem admissible_below_243_final (t v : Nat) (hv : twoVOfT t = 2 * v)
    (hlt : v < 243) (h33 : v ≠ 33) :
    v = 3 ∨ v = 9 ∨ v = 99 := by
  rcases admissible_below_243 t v hv hlt with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact absurd h h33
  · exact Or.inr (Or.inr h)

/-- **Consequence for the search.**  A counterexample smaller than the known
243-vertex example, whose complement is an abelian Cayley graph, can only have
order 99 among the undecided cases - Conway's problem. -/
theorem first_open_candidate (t v : Nat) (hv : twoVOfT t = 2 * v)
    (hlt : v < 243) (h33 : v ≠ 33) (h3 : v ≠ 3) (h9 : v ≠ 9) :
    v = 99 := by
  rcases admissible_below_243_final t v hv hlt h33 with h | h | h
  · exact absurd h h3
  · exact absurd h h9
  · exact h

end ConjectureObstructions.GammaTheta
