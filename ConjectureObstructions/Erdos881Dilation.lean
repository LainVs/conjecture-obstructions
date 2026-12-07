/-
  Erdos Problem 881 - General Dilation Lifting Theorem

  Pure Lean 4 (no Mathlib, no Std, no sorry, no native_decide, no custom axioms).
  Constructively lifts any order-k counterexample A (with 0 in A) to a verified
  minimal asymptotic basis and counterexample A' = {1} U (d + 1)*A of order k + d
  for every d >= k + 1 (i.e., every order k' >= 2k + 1).

  ## What this does NOT claim

  This does **not** narrow the open range 3 <= k <= 16. It says nothing about
  whether any order in that range has a counterexample. What it does is make any
  future counterexample at some order k automatically propagate to all k' >= 2k+1.

  ## What it does do, unlike the sibling file

  The sibling `Erdos881.lean` proves an obstruction that never touches minimality.
  This file uses minimality substantively: `hmin.2 a hAa` is called while showing
  that deleting `(d+1)*a` from the dilated set forces a contradiction via the
  minimality of the original `A`.

  ## Gap versus the paper

  Guillabert-Camelo's Corollary 1.3 (arXiv:2612.07791, 2026-12-07) is a paper-only
  proof (Lean covers only k = 17) that propagates an order-17 counterexample to
  every k >= 18. Being black-box - it never inspects the internal structure of the
  seed counterexample - this theorem must pay for that generality: it only reaches
  k' >= 2k + 1, not k' >= k + 1. That tradeoff is deliberate and is the honest cost
  of a reusable lifting lemma.

  Reference for the problem: https://www.erdosproblems.com/881
-/

namespace ConjectureObstructions.Erdos881Dilation

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def AllIn (S : Nat → Prop) : List Nat → Prop
  | [] => True
  | x :: xs => S x ∧ AllIn S xs

def SetDiff (A B : Nat → Prop) : Nat → Prop :=
  fun x => A x ∧ ¬ B x

def HasExactRep (A : Nat → Prop) (k n : Nat) : Prop :=
  ∃ l : List Nat, l.length = k ∧ AllIn A l ∧ listSum l = n

def IsAsympBasis (A : Nat → Prop) (k : Nat) : Prop :=
  ∃ N : Nat, ∀ n : Nat, n ≥ N → HasExactRep A k n

def IsMinimalAsympBasis (A : Nat → Prop) (k : Nat) : Prop :=
  IsAsympBasis A k ∧ ∀ a : Nat, A a → ¬ IsAsympBasis (fun x => A x ∧ x ≠ a) k

def IsInfinite (S : Nat → Prop) : Prop :=
  ∀ M : Nat, ∃ n : Nat, n ≥ M ∧ S n

def Erdos881Counterexample (A : Nat → Prop) (k : Nat) : Prop :=
  IsMinimalAsympBasis A k ∧
    ∀ B : Nat → Prop, (∀ x, B x → A x) → IsInfinite B → ¬ IsAsympBasis (SetDiff A B) (k + 1)

/-- 伸缩扩张集合 `{1} ∪ m · A`。 -/
def Dilated (A : Nat → Prop) (m : Nat) : Nat → Prop :=
  fun x => x = 1 ∨ ∃ a : Nat, A a ∧ x = m * a

/-! ### 列表构造与基本引理 -/

theorem listSum_append : ∀ l1 l2 : List Nat, listSum (l1 ++ l2) = listSum l1 + listSum l2
  | [], l2 => (Nat.zero_add (listSum l2)).symm
  | x :: xs, l2 => by
    change x + listSum (xs ++ l2) = (x + listSum xs) + listSum l2
    rw [listSum_append xs l2, Nat.add_assoc]

theorem allIn_append {S : Nat → Prop} :
    ∀ {l1 l2 : List Nat}, AllIn S l1 → AllIn S l2 → AllIn S (l1 ++ l2)
  | [], _, _, h2 => h2
  | _ :: _, _, ⟨hx, hxs⟩, h2 => ⟨hx, allIn_append hxs h2⟩

theorem allIn_mono {S T : Nat → Prop} (hsub : ∀ x, S x → T x) :
    ∀ {l : List Nat}, AllIn S l → AllIn T l
  | [], _ => trivial
  | _ :: _, ⟨hx, hxs⟩ => ⟨hsub _ hx, allIn_mono hsub hxs⟩

def scaleList (m : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => (m * x) :: scaleList m xs

theorem scaleList_length (m : Nat) : ∀ l : List Nat, (scaleList m l).length = l.length
  | [] => rfl
  | _ :: xs => congrArg (· + 1) (scaleList_length m xs)

theorem scaleList_sum (m : Nat) : ∀ l : List Nat, listSum (scaleList m l) = m * listSum l
  | [] => (Nat.mul_zero m).symm
  | x :: xs => by
    change m * x + listSum (scaleList m xs) = m * (x + listSum xs)
    rw [scaleList_sum m xs, Nat.mul_add]

theorem allIn_dilated_scale {A : Nat → Prop} {m : Nat} :
    ∀ {l : List Nat}, AllIn A l → AllIn (Dilated A m) (scaleList m l)
  | [], _ => trivial
  | x :: _, ⟨hx, hxs⟩ => ⟨Or.inr ⟨x, hx, rfl⟩, allIn_dilated_scale hxs⟩

def onesList : Nat → List Nat
  | 0 => []
  | r + 1 => 1 :: onesList r

theorem onesList_length : ∀ r : Nat, (onesList r).length = r
  | 0 => rfl
  | r + 1 => congrArg (· + 1) (onesList_length r)

theorem onesList_sum : ∀ r : Nat, listSum (onesList r) = r
  | 0 => rfl
  | r + 1 => by
    change 1 + listSum (onesList r) = r + 1
    rw [onesList_sum r, Nat.add_comm]

theorem allIn_dilated_ones (A : Nat → Prop) (m : Nat) :
    ∀ r : Nat, AllIn (Dilated A m) (onesList r)
  | 0 => trivial
  | r + 1 => ⟨Or.inl rfl, allIn_dilated_ones A m r⟩

def zerosList : Nat → List Nat
  | 0 => []
  | z + 1 => 0 :: zerosList z

theorem zerosList_length : ∀ z : Nat, (zerosList z).length = z
  | 0 => rfl
  | z + 1 => congrArg (· + 1) (zerosList_length z)

theorem zerosList_sum : ∀ z : Nat, listSum (zerosList z) = 0
  | 0 => rfl
  | z + 1 => by
    change 0 + listSum (zerosList z) = 0
    rw [zerosList_sum z]

theorem allIn_dilated_zeros {A : Nat → Prop} (hA0 : A 0) (m : Nat) :
    ∀ z : Nat, AllIn (Dilated A m) (zerosList z)
  | 0 => trivial
  | z + 1 => ⟨Or.inr ⟨0, hA0, (Nat.mul_zero m).symm⟩, allIn_dilated_zeros hA0 m z⟩

/-! ### 算术与模钉死核心引理 -/

theorem le_div_of_mul_le {d N0 n : Nat} (h : (d + 1) * N0 ≤ n) : N0 ≤ n / (d + 1) := by
  match Nat.lt_or_ge (n / (d + 1)) N0 with
  | Or.inr hge => exact hge
  | Or.inl hlt =>
    have h1 : (d + 1) * (n / (d + 1) + 1) ≤ (d + 1) * N0 := Nat.mul_le_mul_left (d + 1) hlt
    have h2 : (d + 1) * (n / (d + 1)) + (d + 1) ≤ (d + 1) * (n / (d + 1)) + n % (d + 1) := by
      rw [← Nat.mul_succ, Nat.div_add_mod n (d + 1)]
      exact Nat.le_trans h1 h
    have h3 : d + 1 ≤ n % (d + 1) := Nat.le_of_add_le_add_left h2
    have h4 : n % (d + 1) < d + 1 := Nat.mod_lt n (Nat.succ_pos d)
    omega

theorem q_le_mul_add_d (d q : Nat) : q ≤ (d + 1) * q + d := by
  have h1 : 1 * q ≤ (d + 1) * q := Nat.mul_le_mul_right q (by omega)
  rw [Nat.one_mul] at h1
  exact Nat.le_trans h1 (Nat.le_add_right _ d)

/-- 将 `Dilated P m` 中的任意列表拆分为 `c` 个 `1` 与一个位于 `P` 中的商列表 `qs`。 -/
theorem split_dilated_list {P : Nat → Prop} {m : Nat} :
    ∀ {l : List Nat}, AllIn (Dilated P m) l →
      ∃ c : Nat, ∃ qs : List Nat,
        c + qs.length = l.length ∧ AllIn P qs ∧ listSum l = m * listSum qs + c
  | [], _ => ⟨0, [], rfl, trivial, by simp [listSum]⟩
  | _ :: xs, ⟨hx, hxs⟩ =>
    match split_dilated_list hxs with
    | ⟨c, qs, hlen, hPqs, hsum⟩ =>
      match hx with
      | Or.inl hx1 =>
        ⟨c + 1, qs,
         by change (c + 1) + qs.length = xs.length + 1; omega,
         hPqs,
         by
           subst hx1
           change 1 + listSum xs = m * listSum qs + (c + 1)
           omega⟩
      | Or.inr ⟨a, hPa, hxa⟩ =>
        ⟨c, a :: qs,
         by change c + (qs.length + 1) = xs.length + 1; omega,
         ⟨hPa, hPqs⟩,
         by
           subst hxa
           change m * a + listSum xs = m * (a + listSum qs) + c
           rw [hsum, Nat.mul_add, Nat.add_assoc]⟩

/-- 模 `(d + 1)` 唯一钉死引理：
    当 `c ≤ 2d` 且 `(d + 1) * s + c = (d + 1) * q + d` 时，必有 `s = q` 且 `c = d`。 -/
theorem modular_pinning {d q s c : Nat}
    (hc : c ≤ 2 * d)
    (heq : (d + 1) * s + c = (d + 1) * q + d) :
    s = q ∧ c = d := by
  have hsq : s = q := by
    match Nat.lt_or_ge s q with
    | Or.inl hlt =>
      have hmul : (d + 1) * (s + 1) ≤ (d + 1) * q := Nat.mul_le_mul_left (d + 1) hlt
      have hstep : (d + 1) * s + (2 * d + 1) ≤ (d + 1) * s + c := by
        rw [heq]
        have h' : (d + 1) * s + (d + 1) + d ≤ (d + 1) * q + d := by
          rw [← Nat.mul_succ]
          exact Nat.add_le_add_right hmul d
        omega
      have hcge : 2 * d + 1 ≤ c := Nat.le_of_add_le_add_left hstep
      omega
    | Or.inr hge =>
      match Nat.lt_or_ge q s with
      | Or.inl hlt =>
        have hmul : (d + 1) * (q + 1) ≤ (d + 1) * s := Nat.mul_le_mul_left (d + 1) hlt
        have hstep : (d + 1) * q + (d + 1) ≤ (d + 1) * q + d := by
          rw [← heq, ← Nat.mul_succ]
          exact Nat.le_trans hmul (Nat.le_add_right _ c)
        have hdge : d + 1 ≤ d := Nat.le_of_add_le_add_left hstep
        omega
      | Or.inr hle => exact Nat.le_antisymm hle hge
  subst hsq
  exact ⟨rfl, Nat.add_left_cancel heq⟩

/-- 一般降阶引理：若 `Dilated P (d + 1)` 对 `(d + 1) * q + d` 有长度 `t + d ≤ 2d` 的表示，
    则 `P` 对 `q` 必有精确 `t`-表示。 -/
theorem exactRep_of_dilated_rep {P : Nat → Prop} {d t q : Nat}
    (ht : t ≤ d)
    (hrep : HasExactRep (Dilated P (d + 1)) (t + d) ((d + 1) * q + d)) :
    HasExactRep P t q :=
  match hrep with
  | ⟨l, hlen, hAll, hsum⟩ =>
    match split_dilated_list hAll with
    | ⟨c, qs, hclen, hPqs, hlsum⟩ =>
      have hc : c ≤ 2 * d := by omega
      have heq : (d + 1) * listSum qs + c = (d + 1) * q + d := Eq.trans hlsum.symm hsum
      match modular_pinning hc heq with
      | ⟨hsq, hcd⟩ =>
        ⟨qs, by omega, hPqs, hsq⟩

theorem allIn_mul_sum {m : Nat} :
    ∀ {l : List Nat}, AllIn (fun x => ∃ a, x = m * a) l → ∃ s, listSum l = m * s
  | [], _ => ⟨0, (Nat.mul_zero m).symm⟩
  | _ :: xs, ⟨⟨a, hxa⟩, hxs⟩ =>
    match allIn_mul_sum hxs with
    | ⟨s, hs⟩ =>
      ⟨a + s, by
        subst hxa
        change m * a + listSum xs = m * (a + s)
        rw [hs, Nat.mul_add]⟩

theorem not_mul_eq_mul_add_one {d N s : Nat} (hd : 1 ≤ d)
    (heq : (d + 1) * s = (d + 1) * N + 1) : False := by
  match Nat.lt_or_ge N s with
  | Or.inl hlt =>
    have hmul : (d + 1) * (N + 1) ≤ (d + 1) * s := Nat.mul_le_mul_left (d + 1) hlt
    rw [heq, Nat.mul_succ] at hmul
    have h1 : d + 1 ≤ 1 := Nat.le_of_add_le_add_left hmul
    omega
  | Or.inr hle =>
    have hmul : (d + 1) * s ≤ (d + 1) * N := Nat.mul_le_mul_left (d + 1) hle
    omega

/-! ### 三大主构件：基性质、极小性保持、反例性质保持 -/

/-- 1. 若 `A` 是 `k` 阶渐近基且 `0 ∈ A`，则 `Dilated A (d + 1)` 是 `k + d` 阶渐近基。 -/
theorem dilated_isAsympBasis {A : Nat → Prop} {k d : Nat}
    (hA0 : A 0) (hbasis : IsAsympBasis A k) :
    IsAsympBasis (Dilated A (d + 1)) (k + d) :=
  match hbasis with
  | ⟨N0, hN0⟩ =>
    ⟨(d + 1) * N0, fun n hn =>
      let q := n / (d + 1)
      let r := n % (d + 1)
      have hq : N0 ≤ q := le_div_of_mul_le hn
      have hr : r < d + 1 := Nat.mod_lt n (Nat.succ_pos d)
      match hN0 q hq with
      | ⟨l, hlen, hAll, hsum⟩ =>
        ⟨scaleList (d + 1) l ++ onesList r ++ zerosList (d - r),
         by
           rw [List.length_append, List.length_append,
               scaleList_length, onesList_length, zerosList_length, hlen]
           omega,
         allIn_append (allIn_append (allIn_dilated_scale hAll) (allIn_dilated_ones A (d + 1) r))
           (allIn_dilated_zeros hA0 (d + 1) (d - r)),
         by
           rw [listSum_append, listSum_append,
               scaleList_sum, onesList_sum, zerosList_sum, hsum]
           have hdm : (d + 1) * q + r = n := Nat.div_add_mod n (d + 1)
           omega⟩⟩

/-- 2. 极小性保持：若 `A` 是 `k` 阶极小渐近基且 `0 ∈ A`、`k + 1 ≤ d`，
    则 `Dilated A (d + 1)` 是 `k + d` 阶极小渐近基。 -/
theorem dilated_isMinimalAsympBasis {A : Nat → Prop} {k d : Nat}
    (hA0 : A 0) (hd : k + 1 ≤ d) (hmin : IsMinimalAsympBasis A k) :
    IsMinimalAsympBasis (Dilated A (d + 1)) (k + d) :=
  ⟨dilated_isAsympBasis hA0 hmin.1, fun x hx =>
    match hx with
    | Or.inl hx1 =>
      -- 情形 2a：删去 `1` 后所有元素均为 `d + 1` 的倍数，无法表示 `(d + 1) * N + 1`
      fun ⟨N, hN⟩ =>
        have hge : (d + 1) * N + 1 ≥ N := by
          have h1 : 1 * N ≤ (d + 1) * N := Nat.mul_le_mul_right N (by omega)
          rw [Nat.one_mul] at h1
          omega
        match hN ((d + 1) * N + 1) hge with
        | ⟨l, _, hAll, hsum⟩ =>
          have hmulAll : AllIn (fun y => ∃ a, y = (d + 1) * a) l :=
            allIn_mono (fun y ⟨hyD, hyne⟩ =>
              match hyD with
              | Or.inl hy1 => False.elim (hyne (Eq.trans hy1 hx1.symm))
              | Or.inr ⟨a, _, hya⟩ => ⟨a, hya⟩) hAll
          match allIn_mul_sum hmulAll with
          | ⟨s, hs⟩ =>
            not_mul_eq_mul_add_one (by omega) (Eq.trans hs.symm hsum)
    | Or.inr ⟨a, hAa, hxa⟩ =>
      -- 情形 2b：删去 `(d + 1) * a`，归约到 `A \ {a}` 并直接调用 `hmin.2 a hAa`
      fun ⟨N', hN'⟩ =>
        hmin.2 a hAa ⟨N', fun q hq =>
          match hN' ((d + 1) * q + d) (Nat.le_trans hq (q_le_mul_add_d d q)) with
          | ⟨l, hlen, hAll, hsum⟩ =>
            have hAll' : AllIn (Dilated (fun b => A b ∧ b ≠ a) (d + 1)) l :=
              allIn_mono (fun y ⟨hyD, hyne⟩ =>
                match hyD with
                | Or.inl hy1 => Or.inl hy1
                | Or.inr ⟨b, hAb, hyb⟩ =>
                  Or.inr ⟨b, ⟨hAb, fun hba => hyne (by subst hba; exact Eq.trans hyb hxa.symm)⟩, hyb⟩)
                hAll
            exactRep_of_dilated_rep (by omega) ⟨l, hlen, hAll', hsum⟩⟩⟩

/-- 3. 主定理（Erdős #881 一般化伸缩提升定理）：
    若 `A` 是 `k` 阶 Erdős #881 反例且 `0 ∈ A`，则对任意 `d ≥ k + 1`，
    `Dilated A (d + 1)` 是 `k + d` 阶 Erdős #881 反例。 -/
theorem erdos881_dilation_lift {A : Nat → Prop} {k d : Nat}
    (hA0 : A 0) (hd : k + 1 ≤ d) (hce : Erdos881Counterexample A k) :
    Erdos881Counterexample (Dilated A (d + 1)) (k + d) :=
  ⟨dilated_isMinimalAsympBasis hA0 hd hce.1, fun B' hsubB' hinfB' hbasis' =>
    let B : Nat → Prop := fun a => A a ∧ B' ((d + 1) * a)
    have hsubB : ∀ a, B a → A a := fun _ h => h.1
    have hinfB : IsInfinite B := fun M =>
      match hinfB' ((d + 1) * M + 2) with
      | ⟨y, hyge, hyB'⟩ =>
        match hsubB' y hyB' with
        | Or.inl hy1 => by omega
        | Or.inr ⟨a, hAa, hya⟩ =>
          have hmul : (d + 1) * M ≤ (d + 1) * a := by omega
          have hMa : M ≤ a := Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos d)
          ⟨a, hMa, ⟨hAa, hya ▸ hyB'⟩⟩
    match hbasis' with
    | ⟨N', hN'⟩ =>
      hce.2 B hsubB hinfB ⟨N', fun q hq =>
        match hN' ((d + 1) * q + d) (Nat.le_trans hq (q_le_mul_add_d d q)) with
        | ⟨l, hlen, hAll, hsum⟩ =>
          have hAll' : AllIn (Dilated (SetDiff A B) (d + 1)) l :=
            allIn_mono (fun y ⟨hyD, hynB'⟩ =>
              match hyD with
              | Or.inl hy1 => Or.inl hy1
              | Or.inr ⟨a, hAa, hya⟩ =>
                Or.inr ⟨a, ⟨hAa, fun hBa => hynB' (hya ▸ hBa.2)⟩, hya⟩) hAll
          have hlen' : l.length = (k + 1) + d := by omega
          exactRep_of_dilated_rep hd ⟨l, hlen', hAll', hsum⟩⟩⟩

#print axioms erdos881_dilation_lift

end ConjectureObstructions.Erdos881Dilation