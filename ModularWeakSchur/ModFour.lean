import ModularWeakSchur.MultiColor

namespace ModularWeakSchur

/-!
# Complete Solution for Modulus `m = 4` in the Congruent Regime

This module proves Theorem C:
1. `mod4_extremal_odd_count`: every weakly `(4q+1)`-sum-free subset of size `4q+3`
   must contain either `1` or `4q+2` odd integers.
2. `ws4_upper_odd`: when `k` is odd, `¬ HasValidColoring 4 k (4q+1) (k * (4q+3))`.
3. `ws4_lower_all`: explicit residue-profile construction achieving `k * (4q+3) - k % 2`.
4. `ws4_exact_all`: `IsModularWeakSchur 4 k (4q+1) (k * (4q+3) - k % 2)` for all `k ≥ 1, q ≥ 1`.
-/

/-! ### Part 1: Parity Helpers and Extremal Odd-Count Dichotomy -/

theorem countP_odd_add_even (L : List Nat) :
    L.countP (fun x => decide (x % 2 = 1)) +
      L.countP (fun x => decide (x % 2 = 0)) = L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    by_cases ha : a % 2 = 1
    · have ha0 : a % 2 ≠ 0 := by omega
      simp [ha, ha0]; omega
    · have ha0 : a % 2 = 0 := by omega
      simp [ha, ha0]; omega

theorem sum_mod2_eq_countP_odd (L : List Nat) :
    L.sum % 2 = L.countP (fun x => decide (x % 2 = 1)) % 2 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.sum_cons, List.countP_cons, Nat.add_mod, ih]
    by_cases ha : a % 2 = 1
    · simp [ha, Nat.add_mod, Nat.add_comm]
    · have ha0 : a % 2 = 0 := by omega
      simp [ha, ha0]

private theorem sum_mod4_eq_mul_of_all_mod4 (L : List Nat) (r : Nat) (hr : r < 4)
    (hall : ∀ x ∈ L, x % 4 = r) :
    L.sum % 4 = (L.length * r) % 4 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_mod]
    have ha : a % 4 = r := hall a (List.mem_cons_self _ _)
    have ht : ∀ x ∈ t, x % 4 = r := fun x hx => hall x (List.mem_cons_of_mem _ hx)
    rw [ha, ih ht, Nat.add_comm r]
    calc
      (t.length * r % 4 + r) % 4 = (t.length * r % 4 + r % 4) % 4 := by
        rw [Nat.mod_eq_of_lt hr]
      _ = (t.length * r + r) % 4 := (Nat.add_mod (t.length * r) r 4).symm

private theorem exists_distinct_with_filter {α : Type} {L : List α} (hnd : L.Nodup)
    (p : α → Bool) (hp : L.countP p ≥ 2) (z : α) :
    ∃ y ∈ L, y ≠ z ∧ p y = true := by
  have hlen : (L.filter p).length ≥ 2 := by
    rw [length_filter_eq_countP]
    exact hp
  match hfeq : L.filter p with
  | [] =>
    rw [hfeq] at hlen; simp at hlen
  | [_] =>
    rw [hfeq] at hlen; simp at hlen
  | a :: b :: _ =>
    have hfnd : (a :: b :: _).Nodup := hfeq ▸ (hnd.filter p)
    rw [List.nodup_cons] at hfnd
    have hab : a ≠ b := fun h => hfnd.1 (h ▸ List.mem_cons_self _ _)
    have ha_mem : a ∈ L.filter p := by rw [hfeq]; exact List.mem_cons_self _ _
    have hb_mem : b ∈ L.filter p := by
      rw [hfeq]; exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
    rw [List.mem_filter] at ha_mem hb_mem
    by_cases haz : a = z
    · exact ⟨b, hb_mem.1, fun hbz => hab (haz.trans hbz.symm), hb_mem.2⟩
    · exact ⟨a, ha_mem.1, haz, ha_mem.2⟩

private theorem exists_with_filter {α : Type} {L : List α}
    (p : α → Bool) (hp : L.countP p ≥ 1) :
    ∃ y ∈ L, p y = true := by
  have hlen : (L.filter p).length ≥ 1 := by
    rw [length_filter_eq_countP]
    exact hp
  match hfeq : L.filter p with
  | [] =>
    rw [hfeq] at hlen; simp at hlen
  | a :: _ =>
    have ha_mem : a ∈ L.filter p := by rw [hfeq]; exact List.mem_cons_self _ _
    rw [List.mem_filter] at ha_mem
    exact ⟨a, ha_mem.1, ha_mem.2⟩

private theorem two_mul_add_mod4_of_even {y z : Nat} (hy : y % 2 = 0) :
    (2 * y + z) % 4 = z % 4 := by
  have h2y : (2 * y) % 4 = 0 := by omega
  rw [Nat.add_mod, h2y, Nat.zero_add, Nat.mod_mod]

private theorem two_mul_add_mod4_of_odd {y z : Nat} (hy : y % 2 = 1) :
    (2 * y + z) % 4 = (z + 2) % 4 := by
  have h2y : (2 * y) % 4 = 2 := by omega
  have h2_mod : 2 % 4 = 2 := rfl
  rw [Nat.add_mod, h2y, Nat.add_comm 2 (z % 4), ← h2_mod, ← Nat.add_mod]

theorem mod4_extremal_odd_count {q : Nat} {A : List Nat} (_hq : q ≥ 1)
    (hAnd : A.Nodup) (hlen : A.length = 4 * q + 3)
    (hwsf : IsWeaklySumFree 4 (4 * q + 1) A) :
    A.countP (fun x => decide (x % 2 = 1)) = 1 ∨
    A.countP (fun x => decide (x % 2 = 1)) = 4 * q + 2 := by
  let O := A.countP (fun x => decide (x % 2 = 1))
  let E := A.countP (fun x => decide (x % 2 = 0))
  have hOE : O + E = 4 * q + 3 := (countP_odd_add_even A).trans hlen
  have hno : ∀ y z : Nat, y ∈ A → z ∈ A → y ≠ z → (2 * y + z) % 4 ≠ A.sum % 4 := by
    intro y z hy hz hyz heq
    exact hwsf ((mod4_sol_iff_dual hAnd hlen).mpr ⟨y, z, hy, hz, hyz, heq⟩)
  have hsum2 : A.sum % 2 = O % 2 := sum_mod2_eq_countP_odd A
  by_cases hOeven : O % 2 = 0
  · by_cases hO_max : O = 4 * q + 2
    · exact Or.inr hO_max
    · exfalso
      have hO_le : O ≤ 4 * q := by omega
      have hE3 : E ≥ 3 := by omega
      have hs4_even : A.sum % 4 = 0 ∨ A.sum % 4 = 2 := by omega
      have hno_s4 : ∀ z ∈ A, z % 4 ≠ A.sum % 4 := by
        intro z hzB hz4
        rcases exists_distinct_with_filter hAnd (fun x => decide (x % 2 = 0)) (by omega) z with
          ⟨y, hyB, hyz, hy_even⟩
        have hy0 : y % 2 = 0 := decide_eq_true_iff.mp hy_even
        have hbad : (2 * y + z) % 4 = A.sum % 4 :=
          (two_mul_add_mod4_of_even hy0).trans hz4
        exact hno y z hyB hzB hyz hbad
      have heven_mod4 : ∀ z ∈ A, z % 2 = 0 → z % 4 = (A.sum % 4 + 2) % 4 := by
        intro z hzB hz2
        have hne := hno_s4 z hzB
        omega
      by_cases hO1 : O ≥ 1
      · rcases exists_with_filter (L := A) (fun x => decide (x % 2 = 1)) hO1 with ⟨y, hyB, hy_odd⟩
        rcases exists_with_filter (L := A) (fun x => decide (x % 2 = 0)) (by change E ≥ 1; omega) with ⟨z, hzB, hz_even⟩
        have hy1 : y % 2 = 1 := decide_eq_true_iff.mp hy_odd
        have hz0 : z % 2 = 0 := decide_eq_true_iff.mp hz_even
        have hyz : y ≠ z := fun h => by subst h; omega
        have hz4 := heven_mod4 z hzB hz0
        have hbad : (2 * y + z) % 4 = A.sum % 4 := by
          rw [two_mul_add_mod4_of_odd hy1, Nat.add_mod z 2 4, hz4]
          omega
        exact hno y z hyB hzB hyz hbad
      · have hO0 : O = 0 := by omega
        have hall_even : ∀ x ∈ A, x % 2 = 0 := by
          intro x hx
          exact Classical.byContradiction fun hne => by
            have hx1 : x % 2 = 1 := by omega
            have hge1 : O ≥ 1 := by
              change A.countP (fun u => decide (u % 2 = 1)) ≥ 1
              rw [← length_filter_eq_countP]
              have hmem : x ∈ A.filter (fun u => decide (u % 2 = 1)) :=
                List.mem_filter.mpr ⟨hx, decide_eq_true hx1⟩
              exact List.length_pos_of_mem hmem
            omega
        have hall_mod4 : ∀ x ∈ A, x % 4 = (A.sum % 4 + 2) % 4 :=
          fun x hx => heven_mod4 x hx (hall_even x hx)
        have hsum4 := sum_mod4_eq_mul_of_all_mod4 A ((A.sum % 4 + 2) % 4) (Nat.mod_lt _ (by omega)) hall_mod4
        rw [hlen] at hsum4
        rcases hs4_even with hs0 | hs2
        · rw [hs0] at hsum4
          have hcalc : (4 * q + 3) * ((0 + 2) % 4) % 4 = 2 := by
            have hmul : (4 * q + 3) * 2 = 2 + (2 * q + 1) * 4 := by omega
            have h24 : (0 + 2) % 4 = 2 := rfl
            rw [h24, hmul, Nat.add_mul_mod_self_right]
          omega
        · rw [hs2] at hsum4
          have h40 : (2 + 2) % 4 = 0 := rfl
          rw [h40, Nat.mul_zero, Nat.zero_mod] at hsum4
          omega
  · have hOodd : O % 2 = 1 := by omega
    by_cases hO1 : O = 1
    · exact Or.inl hO1
    · exfalso
      have hO3 : O ≥ 3 := by omega
      have hs4_odd : A.sum % 4 = 1 ∨ A.sum % 4 = 3 := by omega
      have hno_s4_2 : ∀ z ∈ A, z % 4 ≠ (A.sum % 4 + 2) % 4 := by
        intro z hzB hz4
        rcases exists_distinct_with_filter hAnd (fun x => decide (x % 2 = 1)) (by omega) z with
          ⟨y, hyB, hyz, hy_odd⟩
        have hy1 : y % 2 = 1 := decide_eq_true_iff.mp hy_odd
        have hbad : (2 * y + z) % 4 = A.sum % 4 := by
          rw [two_mul_add_mod4_of_odd hy1, Nat.add_mod z 2 4, hz4]
          omega
        exact hno y z hyB hzB hyz hbad
      have hodd_mod4 : ∀ z ∈ A, z % 2 = 1 → z % 4 = A.sum % 4 := by
        intro z hzB hz1
        have hne := hno_s4_2 z hzB
        omega
      by_cases hE1 : E ≥ 1
      · rcases exists_with_filter (L := A) (fun x => decide (x % 2 = 0)) hE1 with ⟨y, hyB, hy_even⟩
        rcases exists_with_filter (L := A) (fun x => decide (x % 2 = 1)) (by change O ≥ 1; omega) with ⟨z, hzB, hz_odd⟩
        have hy0 : y % 2 = 0 := decide_eq_true_iff.mp hy_even
        have hz1 : z % 2 = 1 := decide_eq_true_iff.mp hz_odd
        have hyz : y ≠ z := fun h => by subst h; omega
        have hz4 := hodd_mod4 z hzB hz1
        have hbad : (2 * y + z) % 4 = A.sum % 4 :=
          (two_mul_add_mod4_of_even hy0).trans hz4
        exact hno y z hyB hzB hyz hbad
      · have hE0 : E = 0 := by omega
        have hall_odd : ∀ x ∈ A, x % 2 = 1 := by
          intro x hx
          exact Classical.byContradiction fun hne => by
            have hx0 : x % 2 = 0 := by omega
            have hge1 : E ≥ 1 := by
              change A.countP (fun u => decide (u % 2 = 0)) ≥ 1
              rw [← length_filter_eq_countP]
              have hmem : x ∈ A.filter (fun u => decide (u % 2 = 0)) :=
                List.mem_filter.mpr ⟨hx, decide_eq_true hx0⟩
              exact List.length_pos_of_mem hmem
            omega
        have hall_mod4 : ∀ x ∈ A, x % 4 = A.sum % 4 :=
          fun x hx => hodd_mod4 x hx (hall_odd x hx)
        have hsum4 := sum_mod4_eq_mul_of_all_mod4 A (A.sum % 4) (Nat.mod_lt _ (by omega)) hall_mod4
        rw [hlen] at hsum4
        rcases hs4_odd with hs1 | hs3
        · rw [hs1, Nat.mul_one] at hsum4
          have hcalc : (4 * q + 3) % 4 = 3 := by
            rw [Nat.add_comm (4 * q) 3, Nat.mul_comm 4 q, Nat.add_mul_mod_self_right]
          omega
        · rw [hs3] at hsum4
          have hcalc : (4 * q + 3) * 3 % 4 = 1 := by
            have hmul : (4 * q + 3) * 3 = 1 + (3 * q + 2) * 4 := by omega
            rw [hmul, Nat.add_mul_mod_self_right]
          omega

/-! ### Part 2: Parity Obstruction Upper Bound for Odd `k` -/

private theorem all_eq_of_sum_eq_mul_of_le (L : List Nat) (f : Nat → Nat) (M : Nat)
    (hle : ∀ c ∈ L, f c ≤ M) (hsum : (L.map f).sum = L.length * M) :
    ∀ c ∈ L, f c = M := by
  induction L with
  | nil => intro _ hc; simp at hc
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at hsum
    have ha_le : f a ≤ M := hle a (List.mem_cons_self _ _)
    have ht_le : ∀ c ∈ t, f c ≤ M := fun c hc => hle c (List.mem_cons_of_mem _ hc)
    have ht_sum_le : ∀ F : List Nat, (∀ c ∈ F, f c ≤ M) → (F.map f).sum ≤ F.length * M := by
      intro F hF
      induction F with
      | nil => simp
      | cons b bs ihb =>
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        have hb := hF b (List.mem_cons_self _ _)
        have hbs := ihb (fun c hc => hF c (List.mem_cons_of_mem _ hc))
        omega
    have htle := ht_sum_le t ht_le
    have ha_eq : f a = M := by omega
    have ht_sum : (t.map f).sum = t.length * M := by omega
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hct
    · exact ha_eq
    · exact ih ht_le ht_sum c hct

private theorem countP_odd_natRange1 (n : Nat) :
    (natRange1 n).countP (fun x => decide (x % 2 = 1)) = (n + 1) / 2 := by
  induction n with
  | zero => simp [natRange1]
  | succ n ih =>
    have hstep : natRange1 (n + 1) = natRange1 n ++ [n + 1] := by
      dsimp [natRange1]
      rw [List.range_succ, List.map_append, List.map_singleton]
    rw [hstep, countP_append_eq, ih]
    have hsing : ([n + 1]).countP (fun x => decide (x % 2 = 1)) =
        if (n + 1) % 2 = 1 then 1 else 0 := by
      simp [List.countP_cons]
    rw [hsing]
    by_cases hodd1 : (n + 1) % 2 = 1
    · simp [hodd1]; omega
    · simp [hodd1]; omega

private theorem countP_filter_comm (p q : Nat → Bool) (L : List Nat) :
    (L.filter q).countP p = (L.filter p).countP q := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    cases hp : p a <;> cases hq : q a <;> simp [List.countP_cons, hp, hq, ih]

private theorem countP_partition_fin (k : Nat) (χ : Nat → Fin k) (L : List Nat) (p : Nat → Bool) :
    ((List.range k).map (fun c => (L.filter (fun x => decide ((χ x).val = c))).countP p)).sum =
      L.countP p := by
  have h1 : ∀ c, (L.filter (fun x => decide ((χ x).val = c))).countP p =
      ((L.filter p).filter (fun x => decide ((χ x).val = c))).length := by
    intro c
    rw [length_filter_eq_countP, countP_filter_comm p (fun x => decide ((χ x).val = c)) L]
  have hmap : (List.range k).map (fun c => (L.filter (fun x => decide ((χ x).val = c))).countP p) =
      (List.range k).map (fun c => ((L.filter p).filter (fun x => decide ((χ x).val = c))).length) := by
    congr 1; ext c; exact h1 c
  rw [hmap, sum_filter_range_fin k χ (L.filter p), length_filter_eq_countP]

private theorem sum_map_mod_eq_mod (L : List Nat) (f : Nat → Nat) (m : Nat) (_hm : m ≥ 1) :
    (L.map f).sum % m = (L.map (fun c => f c % m)).sum % m := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.add_mod (f a), ih]
    have hL := Nat.add_mod (f a % m) ((t.map (fun c => f c % m)).sum) m
    rw [Nat.mod_mod] at hL
    exact hL.symm

theorem ws4_upper_odd (k q : Nat) (_hk : k ≥ 1) (hq : q ≥ 1) (hkodd : k % 2 = 1) :
    ¬ HasValidColoring 4 k (4 * q + 1) (k * (4 * q + 3)) := by
  intro ⟨χ, hχ⟩
  let n := k * (4 * q + 3)
  let I := natRange1 n
  let classList : Nat → List Nat := fun c => I.filter (fun x => decide ((χ x).val = c))
  have hclass_nd : ∀ c, (classList c).Nodup := fun c => (natRange1_nodup n).filter _
  have hclass_wsf : ∀ c < k, IsWeaklySumFree 4 (4 * q + 1) (classList c) := by
    intro c hc ⟨X, y, hXlen, hyXnd, hyXsub, hXsum⟩
    apply hχ ⟨c, hc⟩
    refine ⟨X, y, hXlen, hyXnd, fun a ha => ?_, hXsum⟩
    have ha_cl := hyXsub a ha
    rw [List.mem_filter] at ha_cl
    have ha_rng := mem_natRange1_iff.mp ha_cl.1
    exact ⟨ha_rng.1, ha_rng.2, Fin.ext (decide_eq_true_iff.mp ha_cl.2)⟩
  have hclass_le : ∀ c ∈ List.range k, (classList c).length ≤ 4 * q + 3 := by
    intro c hc
    have hck := List.mem_range.mp hc
    exact Classical.byContradiction fun hgt => by
      have hge : (classList c).length ≥ extremalSize 4 (q * 4 + 1) + 1 := by
        dsimp [extremalSize, extremalExcess]
        omega
      have hsol := extremal_upper 4 q (by omega) hq (classList c) (hclass_nd c) hge
      exact hclass_wsf c hck (by simpa [Nat.mul_comm q 4] using hsol)
  have hsum_len : ((List.range k).map (fun c => (classList c).length)).sum =
      (List.range k).length * (4 * q + 3) := by
    rw [sum_filter_range_fin k χ I, natRange1_length, List.length_range]
  have hclass_len : ∀ c ∈ List.range k, (classList c).length = 4 * q + 3 :=
    all_eq_of_sum_eq_mul_of_le (List.range k) (fun c => (classList c).length) (4 * q + 3)
      hclass_le hsum_len
  let oddFn : Nat → Nat := fun c => (classList c).countP (fun x => decide (x % 2 = 1))
  have hodd_mod : ∀ c ∈ List.range k, oddFn c % (4 * q + 1) = 1 := by
    intro c hc
    have hck := List.mem_range.mp hc
    have hcl := hclass_len c hc
    rcases mod4_extremal_odd_count hq (hclass_nd c) hcl (hclass_wsf c hck) with h1 | h2
    · dsimp [oddFn]; rw [h1]
      exact Nat.mod_eq_of_lt (by omega : 1 < 4 * q + 1)
    · dsimp [oddFn]; rw [h2]
      have heq : 4 * q + 2 = 1 + (4 * q + 1) := by omega
      rw [heq, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega : 1 < 4 * q + 1)
  have hO_total : ((List.range k).map oddFn).sum = (n + 1) / 2 := by
    dsimp [oddFn]
    rw [countP_partition_fin k χ I (fun x => decide (x % 2 = 1)), countP_odd_natRange1]
  have hO_even : 2 * ((List.range k).map oddFn).sum = n + 1 := by
    rw [hO_total]
    have hn_odd : n % 2 = 1 := by
      dsimp [n]
      rw [Nat.mul_mod, hkodd]
      have h4q3 : (4 * q + 3) % 2 = 1 := by omega
      rw [h4q3]
    omega
  have hsum_mod1 : ((List.range k).map oddFn).sum % (4 * q + 1) = k % (4 * q + 1) := by
    rw [sum_map_mod_eq_mod (List.range k) oddFn (4 * q + 1) (by omega)]
    have hcongr : (List.range k).map (fun c => oddFn c % (4 * q + 1)) =
        (List.range k).map (fun _ => 1) := by
      rw [List.map_congr_left]
      exact hodd_mod
    rw [hcongr, map_range_sum_eq_const_mul, Nat.mul_one]
  have h2O_lhs : (2 * ((List.range k).map oddFn).sum) % (4 * q + 1) = (2 * k) % (4 * q + 1) := by
    rw [Nat.mul_mod, hsum_mod1, ← Nat.mul_mod]
  have h2O_rhs : (n + 1) % (4 * q + 1) = (2 * k + 1) % (4 * q + 1) := by
    dsimp [n]
    have heq : k * (4 * q + 3) + 1 = (2 * k + 1) + k * (4 * q + 1) := by
      have h43 : 4 * q + 3 = 2 + (4 * q + 1) := by omega
      rw [h43, Nat.mul_add]
      omega
    rw [heq, Nat.add_mul_mod_self_right]
  have hcontra : (2 * k + 0) % (4 * q + 1) = (2 * k + 1) % (4 * q + 1) := by
    rw [Nat.add_zero, ← h2O_lhs, hO_even, h2O_rhs]
  have h01 := mod_cancel_left (2 * k) 0 1 (4 * q + 1) (by omega) hcontra
  rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 1 < 4 * q + 1)] at h01
  omega

/-! ### Part 3: Explicit All-`k` Construction and Main Theorem C -/

private def balProfile (q r : Nat) : Nat :=
  if r = 1 ∨ r = 2 then q + 1 else q

private def remProfile (k q c r : Nat) : Nat :=
  let s := k / 4
  if k % 4 = 1 then
    balProfile q r
  else if k % 4 = 2 then
    baseProfile 4 q ((r + 4 - (c - 4 * s)) % 4)
  else
    if c - 4 * s < 2 then
      baseProfile 4 q ((r + 4 - (c - 4 * s + 2)) % 4)
    else
      balProfile q r

private def mod4Spec (k q : Nat) : Fin k → Fin 4 → Nat := fun c r =>
  if c.val < 4 * (k / 4) then
    baseProfile 4 q ((r.val + 4 - c.val % 4) % 4)
  else
    remProfile k q c.val r.val

private theorem sum_mod4_four_shifts (q r : Nat) (hr : r < 4) :
    baseProfile 4 q ((r + 4 - 0) % 4) +
    baseProfile 4 q ((r + 4 - 1) % 4) +
    baseProfile 4 q ((r + 4 - 2) % 4) +
    baseProfile 4 q ((r + 4 - 3) % 4) = 4 * q + 3 := by
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr_cases with rfl | rfl | rfl | rfl <;> simp [baseProfile] <;> omega

private theorem sum_mod4_rem_spec (k q s : Nat) (hs : s = k / 4) (r : Nat) (hr : r < 4) :
    ((List.range (k % 4)).map (fun j => remProfile k q (4 * s + j) r)).sum =
      if k % 4 = 0 then 0
      else if k % 4 = 1 then balProfile q r
      else if k % 4 = 2 then (if r = 0 ∨ r = 3 then 2 * q + 1 else 2 * q + 2)
      else 3 * q + 2 := by
  have hk4 : k % 4 < 4 := Nat.mod_lt k (by omega)
  by_cases h0 : k % 4 = 0
  · simp [h0]
  · by_cases h1 : k % 4 = 1
    · rw [h1]
      have hr1 : List.range 1 = [0] := rfl
      rw [hr1]
      simp [remProfile, h1, h0]
    · by_cases h2 : k % 4 = 2
      · rw [h2]
        have hr2 : List.range 2 = [0, 1] := rfl
        rw [hr2]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        dsimp [remProfile]
        have hnot1 : ¬ k % 4 = 1 := by omega
        have hnot0 : ¬ k % 4 = 0 := h0
        simp only [hnot0, hnot1, h2, ← hs, Nat.add_sub_cancel_left, ↓reduceIte]
        have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
        rcases hr_cases with rfl | rfl | rfl | rfl <;> simp [baseProfile] <;> omega
      · have h3 : k % 4 = 3 := by omega
        rw [h3]
        have hr3 : List.range 3 = [0, 1, 2] := rfl
        rw [hr3]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        dsimp [remProfile]
        have hnot1 : ¬ k % 4 = 1 := by omega
        have hnot2 : ¬ k % 4 = 2 := by omega
        have hnot0 : ¬ k % 4 = 0 := h0
        simp only [hnot0, hnot1, hnot2, ← hs, Nat.add_sub_cancel_left, ↓reduceIte]
        have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
        rcases hr_cases with rfl | rfl | rfl | rfl <;> simp [baseProfile, balProfile] <;> omega

private theorem resCount_mod4_target (k q : Nat) (_hk : k ≥ 1) (_hq : q ≥ 1) (r : Nat) (hr : r < 4) :
    resCount (k * (4 * q + 3) - k % 2) 4 r =
      (k / 4) * (4 * q + 3) +
        (if k % 4 = 0 then 0
         else if k % 4 = 1 then balProfile q r
         else if k % 4 = 2 then (if r = 0 ∨ r = 3 then 2 * q + 1 else 2 * q + 2)
         else 3 * q + 2) := by
  let s := k / 4
  let rem := k % 4
  have hk_eq : k = 4 * s + rem := (Nat.div_add_mod k 4).symm
  have hrem_lt : rem < 4 := Nat.mod_lt k (by omega)
  let n := k * (4 * q + 3) - k % 2
  rw [resCount_formula n 4 r (by omega) hr]
  by_cases h0 : rem = 0
  · have hk2 : k % 2 = 0 := by omega
    have hn : n = (s * (4 * q + 3)) * 4 := by
      dsimp [n]
      rw [hk2, Nat.sub_zero, hk_eq, h0, Nat.add_zero]
      rw [Nat.mul_assoc, Nat.mul_comm 4 (s * (4 * q + 3))]
    rw [hn, Nat.mul_div_cancel _ (by omega), Nat.mul_mod_left]
    simp [rem] at h0
    have hr_zero : ¬ (1 ≤ r ∧ r ≤ 0) := by omega
    rw [if_neg hr_zero]
    simp [s, h0]
  · by_cases h1 : rem = 1
    · have hk2 : k % 2 = 1 := by omega
      have hn : n = (s * (4 * q + 3) + q) * 4 + 2 := by
        dsimp [n]
        rw [hk2, hk_eq, h1, Nat.add_mul, Nat.one_mul]
        have h1' : 4 * s * (4 * q + 3) + (4 * q + 3) - 1 =
            (s * (4 * q + 3) + q) * 4 + 2 := by
          have hmul : 4 * s * (4 * q + 3) = s * (4 * q + 3) * 4 := by
            rw [Nat.mul_assoc, Nat.mul_comm 4]
          omega
        exact h1'
      have hdiv : n / 4 = s * (4 * q + 3) + q := by
        rw [hn, Nat.add_comm _ 2, Nat.add_mul_div_right _ _ (by omega),
            Nat.div_eq_of_lt (by omega : 2 < 4), Nat.zero_add]
      have hmod : n % 4 = 2 := by
        rw [hn, Nat.add_comm _ 2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : 2 < 4)]
      rw [hdiv, hmod]
      have hrem1 : k % 4 = 1 := h1
      have hnot0 : ¬ k % 4 = 0 := by omega
      simp only [hnot0, hrem1, ← show s = k / 4 from rfl, ↓reduceIte, balProfile]
      have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases hr_cases with rfl | rfl | rfl | rfl <;> simp <;> omega
    · by_cases h2 : rem = 2
      · have hk2 : k % 2 = 0 := by omega
        have hn : n = (s * (4 * q + 3) + 2 * q + 1) * 4 + 2 := by
          dsimp [n]
          rw [hk2, Nat.sub_zero, hk_eq, h2, Nat.add_mul]
          have h2' : 4 * s * (4 * q + 3) + 2 * (4 * q + 3) =
              (s * (4 * q + 3) + 2 * q + 1) * 4 + 2 := by
            have hmul : 4 * s * (4 * q + 3) = s * (4 * q + 3) * 4 := by
              rw [Nat.mul_assoc, Nat.mul_comm 4]
            omega
          exact h2'
        have hdiv : n / 4 = s * (4 * q + 3) + 2 * q + 1 := by
          rw [hn, Nat.add_comm _ 2, Nat.add_mul_div_right _ _ (by omega),
              Nat.div_eq_of_lt (by omega : 2 < 4), Nat.zero_add]
        have hmod : n % 4 = 2 := by
          rw [hn, Nat.add_comm _ 2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : 2 < 4)]
        rw [hdiv, hmod]
        have hrem2 : k % 4 = 2 := h2
        have hnot0 : ¬ k % 4 = 0 := by omega
        have hnot1 : ¬ k % 4 = 1 := by omega
        simp only [hnot0, hnot1, hrem2, ← show s = k / 4 from rfl, ↓reduceIte]
        have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
        rcases hr_cases with rfl | rfl | rfl | rfl <;> simp <;> omega
      · have h3 : rem = 3 := by omega
        have hk2 : k % 2 = 1 := by omega
        have hn : n = (s * (4 * q + 3) + 3 * q + 2) * 4 := by
          dsimp [n]
          rw [hk2, hk_eq, h3, Nat.add_mul]
          have h3' : 4 * s * (4 * q + 3) + 3 * (4 * q + 3) - 1 =
              (s * (4 * q + 3) + 3 * q + 2) * 4 := by
            have hmul : 4 * s * (4 * q + 3) = s * (4 * q + 3) * 4 := by
              rw [Nat.mul_assoc, Nat.mul_comm 4]
            omega
          exact h3'
        rw [hn, Nat.mul_div_cancel _ (by omega), Nat.mul_mod_left]
        have hnot0 : ¬ k % 4 = 0 := by omega
        have hnot1 : ¬ k % 4 = 1 := by omega
        have hnot2 : ¬ k % 4 = 2 := by omega
        have hnot_r : ¬ (1 ≤ r ∧ r ≤ 0) := by omega
        simp only [hnot0, hnot1, hnot2, hnot_r, ← show s = k / 4 from rfl, ↓reduceIte]
        omega

private theorem mod4_balProfile_wsf {q : Nat} {B : List Nat} (hBnd : B.Nodup)
    (hc : ∀ r < 4, B.countP (fun x => decide (x % 4 = r)) = balProfile q r) :
    IsWeaklySumFree 4 (4 * q + 1) B := by
  have hsum4 : ∀ L : List Nat,
      L.countP (fun x => decide (x % 4 = 0)) +
      L.countP (fun x => decide (x % 4 = 1)) +
      L.countP (fun x => decide (x % 4 = 2)) +
      L.countP (fun x => decide (x % 4 = 3)) = L.length := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.countP_cons, List.length_cons]
      have ha4 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
      rcases ha4 with h0 | h1 | h2 | h3
      · simp [h0]; omega
      · simp [h1]; omega
      · simp [h2]; omega
      · simp [h3]; omega
  have h0 : B.countP (fun x => decide (x % 4 = 0)) = q := by simpa [balProfile] using hc 0 (by omega)
  have h1 : B.countP (fun x => decide (x % 4 = 1)) = q + 1 := by simpa [balProfile] using hc 1 (by omega)
  have h2 : B.countP (fun x => decide (x % 4 = 2)) = q + 1 := by simpa [balProfile] using hc 2 (by omega)
  have h3 : B.countP (fun x => decide (x % 4 = 3)) = q := by simpa [balProfile] using hc 3 (by omega)
  have hlen : B.length = 4 * q + 2 := by
    have := hsum4 B
    omega
  have hodd_split : ∀ L : List Nat,
      L.countP (fun x => decide (x % 2 = 1)) =
        L.countP (fun x => decide (x % 4 = 1)) + L.countP (fun x => decide (x % 4 = 3)) := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.countP_cons]
      have ha4 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
      rcases ha4 with ha | ha | ha | ha
      · simp [ha, show a % 2 = 0 by omega, ih]
      · simp [ha, show a % 2 = 1 by omega, ih]; omega
      · simp [ha, show a % 2 = 0 by omega, ih]
      · simp [ha, show a % 2 = 1 by omega, ih]; omega
  have hodd : B.sum % 2 = 1 := by
    rw [sum_mod2_eq_countP_odd, hodd_split, h1, h3]
    omega
  exact mod4_balanced_wsf hBnd hlen hodd

private theorem range_add_eq_local (a b : Nat) :
    List.range (a + b) = List.range a ++ (List.range b).map (· + a) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
        List.map_singleton, List.append_assoc, Nat.add_comm b a]

theorem ws4_lower_all (k q : Nat) (hk : k ≥ 1) (hq : q ≥ 1) :
    HasValidColoring 4 k (4 * q + 1) (k * (4 * q + 3) - k % 2) := by
  let s := k / 4
  let rem := k % 4
  let n := k * (4 * q + 3) - k % 2
  have hk_eq : k = 4 * s + rem := (Nat.div_add_mod k 4).symm
  have hspec : ∀ r : Fin 4,
      ((List.range k).map (fun i => if hi : i < k then mod4Spec k q ⟨i, hi⟩ r else 0)).sum =
      resCount n 4 r.val := by
    intro r
    have hsplit_range : List.range k = List.range (4 * s) ++ (List.range rem).map (· + 4 * s) :=
      calc
        List.range k = List.range (4 * s + rem) := by rw [hk_eq]
        _ = List.range (4 * s) ++ (List.range rem).map (· + 4 * s) := range_add_eq_local (4 * s) rem
    rw [hsplit_range, List.map_append, sum_append_eq]
    have hpart1 : ((List.range (4 * s)).map
        (fun i => if hi : i < k then mod4Spec k q ⟨i, hi⟩ r else 0)).sum = s * (4 * q + 3) := by
      have hcongr1 : (List.range (4 * s)).map
          (fun i => if hi : i < k then mod4Spec k q ⟨i, hi⟩ r else 0) =
          (List.range (s * 4)).map (fun i => baseProfile 4 q ((r.val + 4 - i % 4) % 4)) := by
        rw [Nat.mul_comm s 4, List.map_congr_left]
        intro i hi
        rw [List.mem_range] at hi
        have hik : i < k := by omega
        simp [hik, mod4Spec, show i < 4 * (k / 4) from hi]
      rw [hcongr1, sum_range_mul_period s 4 _ (fun i => by simp [Nat.add_mod_right])]
      have hr4 : List.range 4 = [0, 1, 2, 3] := rfl
      rw [hr4]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have h0 : 0 % 4 = 0 := rfl
      have h1 : 1 % 4 = 1 := rfl
      have h2 : 2 % 4 = 2 := rfl
      have h3 : 3 % 4 = 3 := rfl
      rw [h0, h1, h2, h3, ← Nat.add_assoc, ← Nat.add_assoc, sum_mod4_four_shifts q r.val r.isLt]
    have hpart2 : (((List.range rem).map (· + 4 * s)).map
        (fun i => if hi : i < k then mod4Spec k q ⟨i, hi⟩ r else 0)).sum =
        ((List.range rem).map (fun j => remProfile k q (4 * s + j) r.val)).sum := by
      rw [List.map_map]
      congr 1
      rw [List.map_congr_left]
      intro j hj
      rw [List.mem_range] at hj
      dsimp only [Function.comp_def]
      rw [Nat.add_comm j (4 * s)]
      have hjk : 4 * s + j < k := by omega
      have hnot : ¬ 4 * s + j < 4 * (k / 4) := by omega
      simp [hjk, mod4Spec, hnot]
    rw [hpart1, hpart2, sum_mod4_rem_spec k q s rfl r.val r.isLt]
    exact (resCount_mod4_target k q hk hq r.val r.isLt).symm
  refine validColoring_of_residueSpec (by omega) hk (mod4Spec k q) hspec ?_
  intro c _hcap
  let B := (natRange1 n).filter (fun x => decide (packColor (by omega) hk (mod4Spec k q) x = c))
  have hBnd : B.Nodup := (natRange1_nodup n).filter _
  have hc_fn : ∀ r, (hr : r < 4) → B.countP (fun x => decide (x % 4 = r)) = mod4Spec k q c ⟨r, hr⟩ := by
    intro r hr
    exact packColor_class_countP (by omega) hk (mod4Spec k q) hspec c ⟨r, hr⟩
  have hBwsf : IsWeaklySumFree 4 (4 * q + 1) B := by
    by_cases hlt : c.val < 4 * s
    · apply mod4_shifted_profile_wsf (s := c.val % 4) hBnd
      intro r hr
      have hc' := hc_fn r hr
      dsimp [mod4Spec] at hc'
      rw [if_pos (show c.val < 4 * (k / 4) from hlt)] at hc'
      rw [Nat.mod_mod]
      exact hc'
    · by_cases h1 : k % 4 = 1
      · apply mod4_balProfile_wsf hBnd
        intro r hr
        have hc' := hc_fn r hr
        dsimp [mod4Spec, remProfile] at hc'
        rw [if_neg (show ¬ c.val < 4 * (k / 4) from hlt), if_pos h1] at hc'
        exact hc'
      · by_cases h2 : k % 4 = 2
        · apply mod4_shifted_profile_wsf (s := c.val - 4 * s) hBnd
          intro r hr
          have hc' := hc_fn r hr
          dsimp [mod4Spec, remProfile] at hc'
          rw [if_neg (show ¬ c.val < 4 * (k / 4) from hlt), if_neg h1, if_pos h2] at hc'
          dsimp only [s]
          rw [Nat.mod_eq_of_lt (by omega : c.val - 4 * (k / 4) < 4)]
          exact hc'
        · have h3 : k % 4 = 3 := by have := Nat.mod_lt k (by omega : 0 < 4); omega
          by_cases hsub : c.val - 4 * s < 2
          · apply mod4_shifted_profile_wsf (s := c.val - 4 * s + 2) hBnd
            intro r hr
            have hc' := hc_fn r hr
            dsimp [mod4Spec, remProfile] at hc'
            rw [if_neg (show ¬ c.val < 4 * (k / 4) from hlt), if_neg h1, if_neg h2,
                if_pos (show c.val - 4 * (k / 4) < 2 from hsub)] at hc'
            dsimp only [s]
            rw [Nat.mod_eq_of_lt (by omega : c.val - 4 * (k / 4) + 2 < 4)]
            exact hc'
          · apply mod4_balProfile_wsf hBnd
            intro r hr
            have hc' := hc_fn r hr
            dsimp [mod4Spec, remProfile] at hc'
            rw [if_neg (show ¬ c.val < 4 * (k / 4) from hlt), if_neg h1, if_neg h2,
                if_neg (show ¬ c.val - 4 * (k / 4) < 2 from hsub)] at hc'
            exact hc'
  intro hsol
  apply hBwsf
  rcases hsol with ⟨X, y, hXlen, hyXnd, hyXsub, hXsum⟩
  refine ⟨X, y, hXlen, hyXnd, fun a ha => ?_, hXsum⟩
  have haS := hyXsub a ha
  rw [List.mem_filter]
  exact ⟨mem_natRange1_iff.mpr ⟨haS.1, haS.2.1⟩, decide_eq_true haS.2.2⟩

theorem ws4_exact_all (k q : Nat) (hk : k ≥ 1) (hq : q ≥ 1) :
    IsModularWeakSchur 4 k (4 * q + 1) (k * (4 * q + 3) - k % 2) := by
  constructor
  · exact ws4_lower_all k q hk hq
  · by_cases heven : k % 2 = 0
    · rw [heven, Nat.sub_zero]
      have hM : extremalSize 4 (q * 4 + 1) = 4 * q + 3 := by
        dsimp [extremalSize, extremalExcess]
        omega
      have hnot := not_hasValidColoring_of_extremal 4 k q (k * (4 * q + 3) + 1)
        (by omega) hk hq (by rw [hM]; exact Nat.le_refl _)
      simpa [Nat.mul_comm q 4] using hnot
    · have hkodd : k % 2 = 1 := by omega
      rw [hkodd]
      have hge : k * (4 * q + 3) - 1 + 1 = k * (4 * q + 3) := by
        have : k * (4 * q + 3) ≥ 1 := by
          have := Nat.mul_le_mul hk (by omega : 4 * q + 3 ≥ 1)
          omega
        omega
      rw [hge]
      exact ws4_upper_odd k q hk hq hkodd

end ModularWeakSchur

