/-
  Erdos Problem 881 - Multiplicity-2 Pinning Obstruction for Counterexamples

  Pure Lean 4 (no Mathlib, no Std, no sorry, no native_dext, no custom axioms).

  ## What this does NOT claim

  This file does **not** settle any open order of Erdos Problem 881.
  It proves one necessary structural condition that any counterexample must satisfy.

  ## Current status of the problem (as of 2026-12-08)

  - k = 1 : positive (immediate)
  - k = 2 : positive (Bruce Lee, Lean, 2026-11-08, Formal Conjectures PR #7858)
  - k = 17: NEGATIVE (Guillabert-Camelo, arXiv:2612.07791, 2026-12-04)
  - k >= 18: NEGATIVE (dilation {u} U m*A, Corollary 1.3, 2026-12-07)
  - **3 <= k <= 16 : OPEN**

  Note: arXiv:2612.07791 initially stated "3 <= k <= 12 open"; that was revised
  upward to 3 <= k <= 16 once the k >= 18 extension landed on 2026-12-07.

  ## What the theorem below establishes

  For any minimal asymptotic basis A of order k with 0 in A, and any infinite
  B subset of A that is 2-decomposable (B subset of (A \\ B) + (A \\ B)),
  there are infinitely many n simultaneously admitting a k-representation and
  every k-representation uses at least two positions from B.

  ## Known limitation (self-reported, verified)

  The minimality hypothesis is **never used** in the proof. The statement holds for
  any k-th-order asymptotic basis satisfying the deletion condition, minimal or not.
  Coupling minimality into this obstruction is the actual open step.

  Reference for the problem: https://www.erdosproblems.com/881
-/

namespace ConjectureObstructions.Erdos881

/-- 本地定义列表求和，避免不同 Lean 4 版本间标准库 simp 引理差异。 -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- 列表 `l` 的每个元素都满足谓词 `S`。 -/
def AllIn (S : Nat → Prop) : List Nat → Prop
  | [] => True
  | x :: xs => S x ∧ AllIn S xs

/-- 证明 `AllIn` 与标准列表成员关系 `∈` 严格等价。 -/
theorem allIn_iff_mem {S : Nat → Prop} : ∀ l : List Nat, AllIn S l ↔ ∀ x, x ∈ l → S x
  | [] => by
    constructor
    · intro _ _ hx; cases hx
    · intro _; trivial
  | a :: xs => by
    constructor
    · intro ⟨ha, hxs⟩ x hx
      cases hx with
      | head => exact ha
      | tail _ hMem => exact (allIn_iff_mem xs).mp hxs x hMem
    · intro h
      refine ⟨h a (by simp), (allIn_iff_mem xs).mpr ?_⟩
      intro x hx
      exact h x (by simp [hx])

/-- 集合差 `A \ B`。 -/
def SetDiff (A B : Nat → Prop) : Nat → Prop :=
  fun x => A x ∧ ¬ B x

/-- 列表 `l` 中没有任何位置落在 `B` 中。 -/
def NoneIn (B : Nat → Prop) : List Nat → Prop
  | [] => True
  | x :: xs => ¬ B x ∧ NoneIn B xs

/-- 列表 `l` 中至少有一个位置落在 `B` 中。 -/
def AtLeastOneIn (B : Nat → Prop) : List Nat → Prop
  | [] => False
  | x :: xs => B x ∨ AtLeastOneIn B xs

/-- 列表 `l` 中至多有一个位置落在 `B` 中。 -/
def AtMostOneIn (B : Nat → Prop) : List Nat → Prop
  | [] => True
  | x :: xs => (B x ∧ NoneIn B xs) ∨ (¬ B x ∧ AtMostOneIn B xs)

/-- 列表 `l` 中至少有两个不同位置落在 `B` 中。 -/
def AtLeastTwoIn (B : Nat → Prop) : List Nat → Prop
  | [] => False
  | x :: xs => (B x ∧ AtLeastOneIn B xs) ∨ AtLeastTwoIn B xs

/-- `n` 在 `A` 中存在精确 `k` 项的加法表示（允许重复使用同一元素）。 -/
def HasExactRep (A : Nat → Prop) (k n : Nat) : Prop :=
  ∃ l : List Nat, l.length = k ∧ AllIn A l ∧ listSum l = n

/-- `A` 是精确 `k` 阶渐近基（当 `0 ∈ A` 时与“至多 `k` 项”等价）。 -/
def IsAsympBasis (A : Nat → Prop) (k : Nat) : Prop :=
  ∃ N : Nat, ∀ n : Nat, n ≥ N → HasExactRep A k n

/-- `A` 是 `k` 阶极小渐近基：删去任意单个元素后不再是 `k` 阶渐近基。 -/
def IsMinimalAsympBasis (A : Nat → Prop) (k : Nat) : Prop :=
  IsAsympBasis A k ∧ ∀ a : Nat, A a → ¬ IsAsympBasis (fun x => A x ∧ x ≠ a) k

/-- `S ⊆ ℕ` 是无穷集（无上界）。 -/
def IsInfinite (S : Nat → Prop) : Prop :=
  ∀ M : Nat, ∃ n : Nat, n ≥ M ∧ S n

/-- `B` 的每个元素都可以写成 `C` 中两个元素之和，即 `B ⊆ C + C`。 -/
def TwoDecomposableIn (B C : Nat → Prop) : Prop :=
  ∀ b : Nat, B b → ∃ x y : Nat, C x ∧ C y ∧ x + y = b

/-- `A` 是 Erdős Problem #881 在 `k` 阶的反例。 -/
def Erdos881Counterexample (A : Nat → Prop) (k : Nat) : Prop :=
  IsMinimalAsympBasis A k ∧
    ∀ B : Nat → Prop, (∀ x, B x → A x) → IsInfinite B → ¬ IsAsympBasis (SetDiff A B) (k + 1)

/-- `n` 的任意 `k`-表示都至少使用 2 个落在 `B` 中的位置。 -/
def PinnedWithMultGe2 (A B : Nat → Prop) (k n : Nat) : Prop :=
  ∀ l : List Nat, l.length = k → AllIn A l → listSum l = n → AtLeastTwoIn B l

theorem noneIn_or_atLeastOneIn (B : Nat → Prop) :
    ∀ l : List Nat, NoneIn B l ∨ AtLeastOneIn B l
  | [] => Or.inl trivial
  | x :: xs =>
    match Classical.em (B x) with
    | Or.inl hx => Or.inr (Or.inl hx)
    | Or.inr hnx =>
      match noneIn_or_atLeastOneIn B xs with
      | Or.inl hnone => Or.inl ⟨hnx, hnone⟩
      | Or.inr hone => Or.inr (Or.inr hone)

theorem atMostOneIn_or_atLeastTwoIn (B : Nat → Prop) :
    ∀ l : List Nat, AtMostOneIn B l ∨ AtLeastTwoIn B l
  | [] => Or.inl trivial
  | x :: xs =>
    match Classical.em (B x) with
    | Or.inl hx =>
      match noneIn_or_atLeastOneIn B xs with
      | Or.inl hnone => Or.inl (Or.inl ⟨hx, hnone⟩)
      | Or.inr hone => Or.inr (Or.inl ⟨hx, hone⟩)
    | Or.inr hnx =>
      match atMostOneIn_or_atLeastTwoIn B xs with
      | Or.inl hmo => Or.inl (Or.inr ⟨hnx, hmo⟩)
      | Or.inr htwo => Or.inr (Or.inr htwo)

theorem allIn_setDiff_of_noneIn {A B : Nat → Prop} :
    ∀ {l : List Nat}, AllIn A l → NoneIn B l → AllIn (SetDiff A B) l
  | [], _, _ => trivial
  | _ :: xs, ⟨hA, hAxs⟩, ⟨hnB, hNone⟩ =>
    ⟨⟨hA, hnB⟩, allIn_setDiff_of_noneIn hAxs hNone⟩

theorem atLeastOneIn_mono {B1 B2 : Nat → Prop} (hsub : ∀ x, B1 x → B2 x) :
    ∀ {l : List Nat}, AtLeastOneIn B1 l → AtLeastOneIn B2 l
  | [], h => False.elim h
  | _ :: _, Or.inl h => Or.inl (hsub _ h)
  | _ :: _, Or.inr h => Or.inr (atLeastOneIn_mono hsub h)

theorem atLeastTwoIn_mono {B1 B2 : Nat → Prop} (hsub : ∀ x, B1 x → B2 x) :
    ∀ {l : List Nat}, AtLeastTwoIn B1 l → AtLeastTwoIn B2 l
  | [], h => False.elim h
  | _ :: _, Or.inl ⟨hx, hxs⟩ => Or.inl ⟨hsub _ hx, atLeastOneIn_mono hsub hxs⟩
  | _ :: _, Or.inr h => Or.inr (atLeastTwoIn_mono hsub h)

/-- 核心展开引理：若 `0 ∈ A \ B` 且 `B ⊆ (A \ B) + (A \ B)`，
    则任意至多含一个 `B` 中位置的 `k`-表示都可以展开为 `A \ B` 中的 `(k + 1)`-表示。 -/
theorem expand_atMostOne {A B : Nat → Prop}
    (h0 : SetDiff A B 0)
    (hdecomp : TwoDecomposableIn B (SetDiff A B)) :
    ∀ l : List Nat, AllIn A l → AtMostOneIn B l →
      ∃ l' : List Nat, l'.length = l.length + 1 ∧ AllIn (SetDiff A B) l' ∧ listSum l' = listSum l
  | [], _, _ =>
    ⟨[0], rfl, ⟨h0, trivial⟩, rfl⟩
  | a :: xs, ⟨hAa, hAxs⟩, hmo =>
    match hmo with
    | Or.inl ⟨hBa, hNone⟩ =>
      match hdecomp a hBa with
      | ⟨x, y, hx, hy, hxy⟩ =>
        ⟨x :: y :: xs,
         rfl,
         ⟨hx, hy, allIn_setDiff_of_noneIn hAxs hNone⟩,
         by
           change x + (y + listSum xs) = a + listSum xs
           rw [← Nat.add_assoc, hxy]⟩
    | Or.inr ⟨hnBa, hmo_xs⟩ =>
      match expand_atMostOne h0 hdecomp xs hAxs hmo_xs with
      | ⟨xs', hlen, hAll', hsum⟩ =>
        ⟨a :: xs',
         congrArg (· + 1) hlen,
         ⟨⟨hAa, hnBa⟩, hAll'⟩,
         congrArg (a + ·) hsum⟩

theorem exists_bound_of_not_infinite {P : Nat → Prop} (h : ¬ IsInfinite P) :
    ∃ M : Nat, ∀ n : Nat, n ≥ M → ¬ P n :=
  Classical.byContradiction fun hne =>
    h fun M =>
      Classical.byContradiction fun hno =>
        hne ⟨M, fun n hn hp => hno ⟨n, hn, hp⟩⟩

theorem exists_rep_not_atLeastTwoIn {A B : Nat → Prop} {k n : Nat}
    (h : ¬ PinnedWithMultGe2 A B k n) :
    ∃ l : List Nat, l.length = k ∧ AllIn A l ∧ listSum l = n ∧ ¬ AtLeastTwoIn B l :=
  Classical.byContradiction fun hne =>
    h fun l hlen hA hsum =>
      Classical.byContradiction fun hnot2 =>
        hne ⟨l, hlen, hA, hsum, hnot2⟩

/-- 充分条件：若 `0 ∈ A \ B`、`B ⊆ (A \ B) + (A \ B)`，且仅有限个 `n` 被 `B` 双重钉死，
    则 `A \ B` 是 `k + 1` 阶渐近基。 -/
theorem asympBasis_succ_of_bounded_pinning {A B : Nat → Prop} {k : Nat}
    (h0 : SetDiff A B 0)
    (hdecomp : TwoDecomposableIn B (SetDiff A B))
    (hfin : ¬ IsInfinite (PinnedWithMultGe2 A B k)) :
    IsAsympBasis (SetDiff A B) (k + 1) :=
  match exists_bound_of_not_infinite hfin with
  | ⟨M, hM⟩ =>
    ⟨M, fun n hn =>
      match exists_rep_not_atLeastTwoIn (hM n hn) with
      | ⟨l, hlen, hA, hsum, hnot2⟩ =>
        have hmo : AtMostOneIn B l :=
          match atMostOneIn_or_atLeastTwoIn B l with
          | Or.inl h => h
          | Or.inr h2 => False.elim (hnot2 h2)
        match expand_atMostOne h0 hdecomp l hA hmo with
        | ⟨l', hlen', hAll', hsum'⟩ =>
          ⟨l', Eq.trans hlen' (congrArg (· + 1) hlen), hAll', Eq.trans hsum' hsum⟩⟩

theorem isInfinite_remove_zero {B : Nat → Prop} (hinf : IsInfinite B) :
    IsInfinite (fun x => B x ∧ x ≠ 0) :=
  fun M =>
    match hinf (M + 1) with
    | ⟨n, hn, hBn⟩ =>
      ⟨n,
       Nat.le_trans (Nat.le_succ M) hn,
       ⟨hBn, fun h0 => Nat.not_succ_le_zero M (h0 ▸ hn)⟩⟩

/-- 主定理（Erdős #881 反例的必要双重钉死障碍）：
    对任意阶数 `k` 与满足 `0 ∈ A` 的 Erdős #881 反例 `A`，
    以及任意满足 `B ⊆ (A \ B) + (A \ B)` 的无穷子集 `B ⊆ A`，
    必然存在无穷多个自然数 `n`，它们在 `A` 中确实存在 `k`-表示，
    且其全部 `k`-表示都至少包含两个落在 `B` 中的位置。 -/
theorem erdos881_counterexample_obstruction
    {A B : Nat → Prop} {k : Nat}
    (hA0 : A 0)
    (hce : Erdos881Counterexample A k)
    (hsub : ∀ x, B x → A x)
    (hinf : IsInfinite B)
    (hdecomp : TwoDecomposableIn B (SetDiff A B)) :
    IsInfinite (fun n => HasExactRep A k n ∧ PinnedWithMultGe2 A B k n) :=
  let B' : Nat → Prop := fun x => B x ∧ x ≠ 0
  have hsub' : ∀ x, B' x → A x := fun x hx => hsub x hx.1
  have hinf' : IsInfinite B' := isInfinite_remove_zero hinf
  have h0' : SetDiff A B' 0 := ⟨hA0, fun h => h.2 rfl⟩
  have hdecomp' : TwoDecomposableIn B' (SetDiff A B') :=
    fun b hb =>
      match hdecomp b hb.1 with
      | ⟨x, y, hx, hy, hxy⟩ =>
        ⟨x, y, ⟨hx.1, fun h => hx.2 h.1⟩, ⟨hy.1, fun h => hy.2 h.1⟩, hxy⟩
  have hnotBasis : ¬ IsAsympBasis (SetDiff A B') (k + 1) :=
    hce.2 B' hsub' hinf'
  have hinfPin' : IsInfinite (PinnedWithMultGe2 A B' k) :=
    Classical.byContradiction fun hfin =>
      hnotBasis (asympBasis_succ_of_bounded_pinning h0' hdecomp' hfin)
  match hce.1.1 with
  | ⟨N0, hN0⟩ =>
    fun M =>
      match hinfPin' (M + N0) with
      | ⟨n, hn, hpin'⟩ =>
        ⟨n,
         Nat.le_trans (Nat.le_add_right M N0) hn,
         ⟨hN0 n (Nat.le_trans (Nat.le_add_left N0 M) hn),
          fun l hlen hA hsum =>
            atLeastTwoIn_mono (fun _ hx => hx.1) (hpin' l hlen hA hsum)⟩⟩

#print axioms erdos881_counterexample_obstruction

end ConjectureObstructions.Erdos881