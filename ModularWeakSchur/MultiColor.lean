import ModularWeakSchur.Extremal

/-!
# Theorem B: Universal Multi-Color Bound & Exact Families

This module establishes:
1. `ws_upper_congruent`: universal linear upper bound
   `¬ HasValidColoring m k (q * m + 1) (k * extremalSize m (q * m + 1) + 1)`
   for all `m ≥ 2`, `k ≥ 1`, `q ≥ 1`.
2. `validColoring_of_residueSpec`: generic residue-packing constructor mapping
   any matrix `spec : Fin k → Fin m → Nat` matching the residue counts of
   `{1, ..., n}` into an explicit coloring `χ : Nat → Fin k` with exact class
   residue cardinalities.
3. Exact multi-color families:
   - `ws_exact_dvd`: `WS_m(s * m, q * m + 1) = (s * m) * extremalSize m (q * m + 1)`
   - `ws_exact_half_even`: `WS_{2t}(s * t, (2r+1)(2t)+1) = (s * t) * extremalSize (2t) ((2r+1)(2t)+1)`
     for `t ≥ 3`
   - `ws_exact_l_one`: `WS_m(k, 1) = k * m` for all `m ≥ 1, k ≥ 1`.
-/

namespace ModularWeakSchur

/-! ### Interval `{1, ..., n}` and Pigeonhole Helpers -/

def natRange1 (n : Nat) : List Nat :=
  (List.range n).map (· + 1)

theorem natRange1_length (n : Nat) : (natRange1 n).length = n := by
  simp [natRange1]

theorem natRange1_nodup (n : Nat) : (natRange1 n).Nodup := by
  dsimp [natRange1]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, nodup_append_iff]
    refine ⟨ih, by simp, ?_⟩
    intro x hx hy
    rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    simp only [List.mem_singleton] at hy
    omega

theorem mem_natRange1_iff {n x : Nat} : x ∈ natRange1 n ↔ 1 ≤ x ∧ x ≤ n := by
  dsimp [natRange1]
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    omega
  · rintro ⟨h1, hn⟩
    refine ⟨x - 1, List.mem_range.mpr (by omega), by omega⟩

theorem map_range_sum_eq_const_mul (k v : Nat) :
    ((List.range k).map (fun _ => v)).sum = k * v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, sum_append_eq, ih]
    simp [Nat.add_mul, Nat.one_mul]

private theorem sum_map_ite_zero_of_not_mem (c₀ : Nat) (f : Nat → Nat) (t : List Nat)
    (hnot : c₀ ∉ t) :
    (t.map (fun c => if c₀ = c then f c else 0)).sum = 0 := by
  induction t with
  | nil => simp
  | cons b bs ihb =>
    rw [List.map_cons, List.sum_cons]
    have hne : c₀ ≠ b := fun h => hnot (h ▸ List.mem_cons_self _ _)
    have hsub : c₀ ∉ bs := fun h => hnot (List.mem_cons_of_mem _ h)
    simp [hne, ihb hsub]

private theorem sum_map_ite_unique (c₀ : Nat) (F : List Nat)
    (hmem : c₀ ∈ F) (hnd : F.Nodup) :
    (F.map (fun c => if c₀ = c then 1 else 0)).sum = 1 := by
  induction F with
  | nil => simp at hmem
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hmem with rfl | hc₀t
    · have hzero : (t.map (fun c => if c₀ = c then 1 else 0)).sum = 0 :=
        sum_map_ite_zero_of_not_mem c₀ (fun _ => 1) t hnd.1
      simp [hzero]
    · have hne : c₀ ≠ a := fun h => hnd.1 (h ▸ hc₀t)
      simp [hne, ih hc₀t hnd.2]

theorem sum_filter_range_fin (k : Nat) (χ : Nat → Fin k) (L : List Nat) :
    ((List.range k).map (fun c => (L.filter (fun x => decide ((χ x).val = c))).length)).sum =
      L.length := by
  induction L with
  | nil =>
    simp only [List.filter_nil, List.length_nil]
    have hzero : ∀ F : List Nat, (F.map (fun _ => (0 : Nat))).sum = 0 := by
      intro F; induction F with | nil => simp | cons _ _ ih => simp [ih]
    exact hzero (List.range k)
  | cons x xs ih =>
    have hsplit : (List.range k).map (fun c => ((x :: xs).filter (fun y => decide ((χ y).val = c))).length) =
        (List.range k).map (fun c =>
          (xs.filter (fun y => decide ((χ y).val = c))).length + (if (χ x).val = c then 1 else 0)) := by
      congr 1
      ext c
      simp only [List.filter_cons]
      by_cases hxc : (χ x).val = c
      · simp [hxc]
      · simp [hxc]
    have hsum_add : ∀ {α : Type} (F : List α) (f g : α → Nat),
        (F.map (fun c => f c + g c)).sum = (F.map f).sum + (F.map g).sum := by
      intro α F f g
      induction F with
      | nil => simp
      | cons a t iha => simp [List.map_cons, List.sum_cons, iha]; omega
    rw [hsplit, hsum_add, ih]
    have h1 : ((List.range k).map (fun c => if (χ x).val = c then 1 else 0)).sum = 1 :=
      sum_map_ite_unique (χ x).val (List.range k) (List.mem_range.mpr (χ x).isLt) (List.nodup_range k)
    rw [h1, List.length_cons]

theorem pigeonhole_list_sum {α : Type} (L : List α) (f : α → Nat) (M : Nat)
    (hsum : (L.map f).sum ≥ L.length * M + 1) :
    ∃ c ∈ L, f c ≥ M + 1 := by
  induction L with
  | nil => simp at hsum
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at hsum
    by_cases ha : f a ≥ M + 1
    · exact ⟨a, List.mem_cons_self _ _, ha⟩
    · have htsum : (t.map f).sum ≥ t.length * M + 1 := by omega
      rcases ih htsum with ⟨c, hct, hfc⟩
      exact ⟨c, List.mem_cons_of_mem _ hct, hfc⟩

/-! ### Theorem B Part 1: Universal Upper Bound -/

theorem not_hasValidColoring_of_extremal (m k q n : Nat)
    (hm : m ≥ 2) (_hk : k ≥ 1) (hq : q ≥ 1)
    (hn : n ≥ k * extremalSize m (q * m + 1) + 1) :
    ¬ HasValidColoring m k (q * m + 1) n := by
  intro ⟨χ, hχ⟩
  let I := natRange1 n
  let classList : Nat → List Nat := fun c => I.filter (fun x => decide ((χ x).val = c))
  have hsum : ((List.range k).map (fun c => (classList c).length)).sum = n := by
    simpa [I, classList, natRange1_length] using sum_filter_range_fin k χ I
  have hge : ((List.range k).map (fun c => (classList c).length)).sum ≥
      (List.range k).length * extremalSize m (q * m + 1) + 1 := by
    rw [hsum, List.length_range]
    exact hn
  rcases pigeonhole_list_sum (List.range k) (fun c => (classList c).length)
      (extremalSize m (q * m + 1)) hge with ⟨c, hc_mem, hclen⟩
  have hck : c < k := List.mem_range.mp hc_mem
  have hcnd : (classList c).Nodup := (natRange1_nodup n).filter _
  have hsol := extremal_upper m q hm hq (classList c) hcnd hclen
  apply hχ ⟨c, hck⟩
  apply hasWeakSchurSol_of_pred_list _ hsol
  intro x hx
  rw [List.mem_filter] at hx
  have hrange := mem_natRange1_iff.mp hx.1
  have hcol : χ x = ⟨c, hck⟩ := Fin.ext (decide_eq_true_iff.mp hx.2)
  exact ⟨hrange.1, hrange.2, hcol⟩

/-- Universal linear upper bound for `WS_m(k, q*m + 1)`. -/
theorem ws_upper_congruent (m k q : Nat) (hm : m ≥ 2) (hk : k ≥ 1) (hq : q ≥ 1) :
    ¬ HasValidColoring m k (q * m + 1) (k * extremalSize m (q * m + 1) + 1) :=
  not_hasValidColoring_of_extremal m k q _ hm hk hq (Nat.le_refl _)

/-! ### Generic Residue-Packing Coloring Construction -/

def resCount (n m r : Nat) : Nat :=
  (natRange1 n).countP (fun x => decide (x % m = r))

theorem resCount_formula (n m r : Nat) (hm : m ≥ 1) (hr : r < m) :
    resCount n m r = n / m + (if 1 ≤ r ∧ r ≤ n % m then 1 else 0) := by
  induction n with
  | zero =>
    simp [resCount, natRange1]
    split <;> omega
  | succ n ih =>
    have hstep : natRange1 (n + 1) = natRange1 n ++ [n + 1] := by
      dsimp [natRange1]
      rw [List.range_succ, List.map_append, List.map_singleton]
    have hcp : resCount (n + 1) m r =
        resCount n m r + (if (n + 1) % m = r then 1 else 0) := by
      dsimp [resCount]
      rw [hstep, countP_append_eq]
      simp [List.countP_cons]
    rw [hcp, ih]
    have hmod_lt : n % m < m := Nat.mod_lt n hm
    have hdiv := Nat.div_add_mod n m
    by_cases hwrap : n % m + 1 < m
    · have hdiv_eq : (n + 1) / m = n / m := by
        have heq : n + 1 = (n % m + 1) + (n / m) * m := by
          rw [Nat.mul_comm (n / m) m]; omega
        rw [heq, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hwrap, Nat.zero_add]
      have hmod_eq : (n + 1) % m = n % m + 1 := by
        have heq : n + 1 = (n % m + 1) + (n / m) * m := by
          rw [Nat.mul_comm (n / m) m]; omega
        rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hwrap]
      rw [hdiv_eq, hmod_eq]
      split <;> split <;> split <;> omega
    · have hnm : n % m + 1 = m := by omega
      have hdiv_eq : (n + 1) / m = n / m + 1 := by
        have heq : n + 1 = (n / m + 1) * m := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n / m) m]; omega
        rw [heq, Nat.mul_div_cancel _ hm]
      have hmod_eq : (n + 1) % m = 0 := by
        have heq : n + 1 = (n / m + 1) * m := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n / m) m]; omega
        rw [heq, Nat.mul_mod_left]
      rw [hdiv_eq, hmod_eq]
      by_cases hr0 : r = 0
      · subst hr0; simp
      · have hr1 : 1 ≤ r := by omega
        have hr_le : r ≤ n % m := by omega
        have hne : ¬ (0 = r) := fun h => hr0 h.symm
        simp [hr1, hr_le, hne]
        omega

theorem resCount_mul (q m r : Nat) (hm : m ≥ 1) (hr : r < m) :
    resCount (q * m) m r = q := by
  rw [resCount_formula (q * m) m r hm hr, Nat.mul_div_cancel _ hm, Nat.mul_mod_left]
  split <;> omega

private theorem resCount_at_step (n m : Nat) (hm : m ≥ 1) :
    resCount n m ((n + 1) % m) = n / m := by
  rw [resCount_formula n m ((n + 1) % m) hm (Nat.mod_lt _ hm)]
  have hmod_lt : n % m < m := Nat.mod_lt n hm
  by_cases hwrap : n % m + 1 < m
  · have hmod_eq : (n + 1) % m = n % m + 1 := by
      have hdiv := Nat.div_add_mod n m
      have heq : n + 1 = (n % m + 1) + (n / m) * m := by
        rw [Nat.mul_comm (n / m) m]; omega
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hwrap]
    rw [hmod_eq]
    split <;> omega
  · have hnm : n % m + 1 = m := by omega
    have hmod_eq : (n + 1) % m = 0 := by
      have hdiv := Nat.div_add_mod n m
      have heq : n + 1 = (n / m + 1) * m := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n / m) m]; omega
      rw [heq, Nat.mul_mod_left]
    rw [hmod_eq]
    simp

private theorem natRange1_filter_map_rank (n m r : Nat) (hm : m ≥ 1) :
    ((natRange1 n).filter (fun x => decide (x % m = r))).map (fun x => (x - 1) / m) =
      List.range (resCount n m r) := by
  induction n with
  | zero => simp [natRange1, resCount]
  | succ n ih =>
    have hstep : natRange1 (n + 1) = natRange1 n ++ [n + 1] := by
      dsimp [natRange1]
      rw [List.range_succ, List.map_append, List.map_singleton]
    have hcp : resCount (n + 1) m r =
        resCount n m r + (if (n + 1) % m = r then 1 else 0) := by
      dsimp [resCount]
      rw [hstep, countP_append_eq]
      simp [List.countP_cons]
    rw [hstep, List.filter_append, List.map_append, ih, hcp]
    by_cases hrem : (n + 1) % m = r
    · have hdec : decide ((n + 1) % m = r) = true := decide_eq_true hrem
      have hr_eq : resCount n m r = n / m := hrem ▸ resCount_at_step n m hm
      simp only [List.filter_cons, List.filter_nil, hdec, ↓reduceIte,
        List.map_cons, List.map_nil, Nat.add_sub_cancel]
      rw [if_pos hrem, hr_eq, List.range_succ]
    · have hdec : decide ((n + 1) % m = r) = false := decide_eq_false hrem
      simp [List.filter_cons, List.filter_nil, hdec, hrem]

def findColorIdx (f : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | 1, _ => 0
  | k + 2, idx =>
    if idx < f 0 then 0 else 1 + findColorIdx (fun i => f (i + 1)) (k + 1) (idx - f 0)

private theorem findColorIdx_lt (f : Nat → Nat) (k idx : Nat) (hk : k ≥ 1) :
    findColorIdx f k idx < k := by
  induction k generalizing f idx with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [findColorIdx]
    | succ k' =>
      dsimp [findColorIdx]
      by_cases hlt : idx < f 0
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        have hih := ih (fun i => f (i + 1)) (idx - f 0) (by omega)
        omega

private theorem range_add_eq (a b : Nat) :
    List.range (a + b) = List.range a ++ (List.range b).map (· + a) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
        List.map_singleton, List.append_assoc, Nat.add_comm b a]

private theorem countP_range_add_shift (a b : Nat) (p : Nat → Bool) :
    (List.range (a + b)).countP p =
      (List.range a).countP p + (List.range b).countP (fun j => p (j + a)) := by
  rw [range_add_eq, countP_append_eq]
  congr 1
  induction (List.range b) with
  | nil => simp
  | cons x xs ih => simp [List.map_cons, List.countP_cons, ih]

private theorem findColorIdx_ge_add (f : Nat → Nat) (k j : Nat) :
    findColorIdx f (k + 2) (j + f 0) = 1 + findColorIdx (fun i => f (i + 1)) (k + 1) j := by
  dsimp [findColorIdx]
  have hnot : ¬ (j + f 0 < f 0) := by omega
  simp [hnot, Nat.add_sub_cancel]

private theorem findColorIdx_lt_f0 (f : Nat → Nat) (k j : Nat) (hj : j < f 0) :
    findColorIdx f (k + 1) j = 0 := by
  cases k with
  | zero => simp [findColorIdx]
  | succ k' =>
    dsimp [findColorIdx]
    simp [hj]

private theorem countP_findColorIdx (f : Nat → Nat) (k : Nat) (c : Nat) (hc : c < k) :
    (List.range (((List.range k).map f).sum)).countP (fun idx => decide (findColorIdx f k idx = c)) =
      f c := by
  induction k generalizing f c with
  | zero => omega
  | succ k ih =>
    have hsum_step : ((List.range (k + 1)).map f).sum =
        f 0 + ((List.range k).map (fun i => f (i + 1))).sum := by
      have hmap_shift : ∀ n (g : Nat → Nat),
          ((List.range (n + 1)).map g).sum = g 0 + ((List.range n).map (fun i => g (i + 1))).sum := by
        intro n g
        induction n generalizing g with
        | zero => rw [List.range_succ]; simp
        | succ n ihn =>
          rw [List.range_succ, List.map_append, List.map_singleton, sum_append_eq]
          have hsing1 : [g (n + 1)].sum = g (n + 1) := by simp
          rw [hsing1, ihn g]
          have hr : List.range (n + 1) = List.range n ++ [n] := List.range_succ n
          rw [hr, List.map_append, List.map_singleton, sum_append_eq]
          have hsing2 : [g (n + 1)].sum = g (n + 1) := by simp
          rw [hsing2]
          omega
      exact hmap_shift k f
    rw [hsum_step, countP_range_add_shift]
    cases k with
    | zero =>
      have hc0 : c = 0 := by omega
      subst hc0
      simp only [List.range_zero, List.map_nil, List.sum_nil, List.countP_nil, Nat.add_zero]
      rw [← length_filter_eq_countP]
      have hfilt : (List.range (f 0)).filter (fun idx => decide (findColorIdx f 1 idx = 0)) =
          List.range (f 0) := by
        rw [List.filter_eq_self]
        intro idx hidx
        rw [List.mem_range] at hidx
        exact decide_eq_true (findColorIdx_lt_f0 f 0 idx hidx)
      rw [hfilt, List.length_range]
    | succ k' =>
      cases c with
      | zero =>
        have h1 : (List.range (f 0)).countP (fun idx => decide (findColorIdx f (k' + 2) idx = 0)) =
            f 0 := by
          rw [← length_filter_eq_countP]
          have hfilt : (List.range (f 0)).filter
              (fun idx => decide (findColorIdx f (k' + 2) idx = 0)) = List.range (f 0) := by
            rw [List.filter_eq_self]
            intro idx hidx
            rw [List.mem_range] at hidx
            exact decide_eq_true (findColorIdx_lt_f0 f (k' + 1) idx hidx)
          rw [hfilt, List.length_range]
        have h2 : (List.range ((List.range (k' + 1)).map (fun i => f (i + 1))).sum).countP
            (fun j => decide (findColorIdx f (k' + 2) (j + f 0) = 0)) = 0 := by
          rw [← length_filter_eq_countP]
          have hfilt : (List.range ((List.range (k' + 1)).map (fun i => f (i + 1))).sum).filter
              (fun j => decide (findColorIdx f (k' + 2) (j + f 0) = 0)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro j _ hdec
            rw [findColorIdx_ge_add f k' j] at hdec
            have h0 := decide_eq_true_iff.mp hdec
            omega
          simp [hfilt]
        rw [h1, h2, Nat.add_zero]
      | succ c' =>
        have h1 : (List.range (f 0)).countP
            (fun idx => decide (findColorIdx f (k' + 2) idx = c' + 1)) = 0 := by
          rw [← length_filter_eq_countP]
          have hfilt : (List.range (f 0)).filter
              (fun idx => decide (findColorIdx f (k' + 2) idx = c' + 1)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro idx hidx hdec
            rw [List.mem_range] at hidx
            rw [findColorIdx_lt_f0 f (k' + 1) idx hidx] at hdec
            have := decide_eq_true_iff.mp hdec
            omega
          simp [hfilt]
        have h2 : (List.range ((List.range (k' + 1)).map (fun i => f (i + 1))).sum).countP
            (fun j => decide (findColorIdx f (k' + 2) (j + f 0) = c' + 1)) =
            (List.range ((List.range (k' + 1)).map (fun i => f (i + 1))).sum).countP
            (fun j => decide (findColorIdx (fun i => f (i + 1)) (k' + 1) j = c')) := by
          congr 1
          ext j
          rw [findColorIdx_ge_add f k' j]
          have hadd1 : ∀ a b : Nat, (1 + a = b + 1) ↔ (a = b) := fun a b => by omega
          simp [hadd1]
        rw [h1, Nat.zero_add, h2]
        exact ih (fun i => f (i + 1)) c' (by omega)

def packColor {m k : Nat} (hm : m ≥ 1) (hk : k ≥ 1) (spec : Fin k → Fin m → Nat) :
    Nat → Fin k := fun x =>
  let r : Fin m := ⟨x % m, Nat.mod_lt x hm⟩
  let f : Nat → Nat := fun i => if hi : i < k then spec ⟨i, hi⟩ r else 0
  ⟨findColorIdx f k ((x - 1) / m), findColorIdx_lt f k ((x - 1) / m) hk⟩

private theorem countP_map_eq {α β : Type} (L : List α) (g : α → β) (p : β → Bool) :
    (L.map g).countP p = L.countP (fun x => p (g x)) := by
  induction L with
  | nil => simp
  | cons a t ih => simp [List.map_cons, List.countP_cons, ih]

private theorem countP_and_filter {α : Type} (L : List α) (p q : α → Bool) :
    (L.filter p).countP q = L.countP (fun x => p x && q x) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.countP_cons]
    cases hpa : p a
    · simp [ih]
    · simp [List.countP_cons, ih]

theorem packColor_class_res_list {n m k : Nat} (hm : m ≥ 1) (hk : k ≥ 1)
    (spec : Fin k → Fin m → Nat)
    (hspec : ∀ r : Fin m, ((List.range k).map (fun i => if hi : i < k then spec ⟨i, hi⟩ r else 0)).sum =
      resCount n m r.val)
    (c : Fin k) (r : Fin m) :
    (natRange1 n).countP (fun x => decide (x % m = r.val) && decide (packColor hm hk spec x = c)) =
      spec c r := by
  rw [← countP_and_filter]
  let f : Nat → Nat := fun i => if hi : i < k then spec ⟨i, hi⟩ r else 0
  have h1 : ((natRange1 n).filter (fun x => decide (x % m = r.val))).countP
      (fun x => decide (packColor hm hk spec x = c)) =
      ((natRange1 n).filter (fun x => decide (x % m = r.val))).countP
      (fun x => decide (findColorIdx f k ((x - 1) / m) = c.val)) := by
    rw [← length_filter_eq_countP, ← length_filter_eq_countP]
    congr 1
    apply List.filter_congr
    intro x hx
    rw [List.mem_filter] at hx
    have hxr : x % m = r.val := decide_eq_true_iff.mp hx.2
    have hfin : (⟨x % m, Nat.mod_lt x hm⟩ : Fin m) = r := Fin.ext hxr
    have hval_eq : (packColor hm hk spec x).val = findColorIdx f k ((x - 1) / m) := by
      dsimp [packColor]
      rw [hfin]
    have hiff : packColor hm hk spec x = c ↔ findColorIdx f k ((x - 1) / m) = c.val := by
      rw [← hval_eq]
      exact Fin.ext_iff
    by_cases h : packColor hm hk spec x = c
    · have h' := hiff.mp h; simp [h, h']
    · have h' : findColorIdx f k ((x - 1) / m) ≠ c.val := fun hx => h (hiff.mpr hx)
      simp [h, h']
  rw [h1]
  have hmap := natRange1_filter_map_rank n m r.val hm
  have h2 := countP_map_eq ((natRange1 n).filter (fun x => decide (x % m = r.val)))
    (fun x => (x - 1) / m) (fun idx => decide (findColorIdx f k idx = c.val))
  rw [hmap] at h2
  rw [← h2, ← hspec r]
  have hcf := countP_findColorIdx f k c.val c.isLt
  have hfc : f c.val = spec c r := by
    dsimp [f]
    simp [c.isLt]
  exact hcf.trans hfc

theorem packColor_class_countP {n m k : Nat} (hm : m ≥ 1) (hk : k ≥ 1)
    (spec : Fin k → Fin m → Nat)
    (hspec : ∀ r : Fin m, ((List.range k).map (fun i => if hi : i < k then spec ⟨i, hi⟩ r else 0)).sum =
      resCount n m r.val)
    (c : Fin k) (r : Fin m) :
    ((natRange1 n).filter (fun x => decide (packColor hm hk spec x = c))).countP
      (fun x => decide (x % m = r.val)) = spec c r := by
  rw [countP_and_filter]
  have heq : (fun x => decide (packColor hm hk spec x = c) && decide (x % m = r.val)) =
      (fun x => decide (x % m = r.val) && decide (packColor hm hk spec x = c)) := by
    ext x; simp [Bool.and_comm]
  rw [heq]
  exact packColor_class_res_list hm hk spec hspec c r

theorem validColoring_of_residueSpec {n m k l : Nat} (hm : m ≥ 1) (hk : k ≥ 1)
    (spec : Fin k → Fin m → Nat)
    (hspec : ∀ r : Fin m, ((List.range k).map (fun i => if hi : i < k then spec ⟨i, hi⟩ r else 0)).sum =
      resCount n m r.val)
    (hwsf : ∀ c : Fin k,
      (∀ r : Fin m, BoundedClassCount
        (fun x => 1 ≤ x ∧ x ≤ n ∧ packColor hm hk spec x = c)
        (fun x => x % m = r.val) (spec c r)) →
      ¬ HasWeakSchurSolPred m l (fun x => 1 ≤ x ∧ x ≤ n ∧ packColor hm hk spec x = c)) :
    HasValidColoring m k l n := by
  refine ⟨packColor hm hk spec, fun c => hwsf c ?_⟩
  intro r L hLnd hL
  have hsub : ∀ x ∈ L, x ∈ (natRange1 n).filter
      (fun x => decide (x % m = r.val) && decide (packColor hm hk spec x = c)) := by
    intro x hx
    rw [List.mem_filter]
    have hLx := hL x hx
    refine ⟨mem_natRange1_iff.mpr ⟨hLx.1.1, hLx.1.2.1⟩, ?_⟩
    simp [hLx.1.2.2, hLx.2]
  have hle := nodup_length_le_of_subset hLnd hsub
  rw [length_filter_eq_countP, packColor_class_res_list hm hk spec hspec c r] at hle
  exact hle

/-! ### Helper for Residue-Count Sums & Modular Sums -/

theorem sum_range_mul_period (s m : Nat) (f : Nat → Nat) (hper : ∀ i, f (i + m) = f i) :
    ((List.range (s * m)).map f).sum = s * ((List.range m).map f).sum := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hmul : (s + 1) * m = s * m + m := by rw [Nat.add_mul, Nat.one_mul]
    rw [hmul, range_add_eq, List.map_append, sum_append_eq, ih]
    have hshift : ((List.range m).map (· + s * m)).map f = (List.range m).map f := by
      rw [List.map_map]
      congr 1
      ext i
      have hper_s : ∀ t j, f (j + t * m) = f j := by
        intro t j
        induction t with
        | zero => simp
        | succ t iht =>
          have heq : j + (t + 1) * m = (j + t * m) + m := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
          rw [heq, hper, iht]
      exact hper_s s i
    rw [hshift, Nat.add_mul, Nat.one_mul]

private theorem nodup_map_cyclic_shift (m r : Nat) (hm : m ≥ 1) (hr : r < m) :
    ((List.range m).map (fun i => (r + m - i % m) % m)).Nodup := by
  let g : Nat → Nat := fun i => (r + m - i % m) % m
  have hinj : ∀ i₁ i₂ : Nat, i₁ < m → i₂ < m → g i₁ = g i₂ → i₁ = i₂ := by
    intro i₁ i₂ hi₁ hi₂ heq
    dsimp [g] at heq
    rw [Nat.mod_eq_of_lt hi₁, Nat.mod_eq_of_lt hi₂] at heq
    have h1 : (r + m - i₁ + i₁) % m = (r + m - i₂ + i₁) % m := by
      rw [Nat.add_mod (r + m - i₁), heq, ← Nat.add_mod]
    have heq1 : r + m - i₁ + i₁ = r + m := by omega
    rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt hr] at h1
    have hR := congrArg (fun t => (t + i₂) % m) h1
    dsimp only at hR
    have hmod2 : ((r + m - i₂ + i₁) % m + i₂) % m = (r + m - i₂ + i₁ + i₂) % m := by
      rw [Nat.add_mod ((r + m - i₂ + i₁) % m) i₂ m, Nat.mod_mod, ← Nat.add_mod]
    have h2 : (r + i₂) % m = (r + m - i₂ + i₁ + i₂) % m := hR.trans hmod2
    have heq2 : r + m - i₂ + i₁ + i₂ = (r + i₁) + m := by omega
    rw [heq2, Nat.add_mod_right] at h2
    have hcan := mod_cancel_left r i₂ i₁ m hm h2
    rw [Nat.mod_eq_of_lt hi₂, Nat.mod_eq_of_lt hi₁] at hcan
    exact hcan.symm
  have haux : ∀ n : Nat, n ≤ m → ((List.range n).map g).Nodup := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.map_append, List.map_singleton, nodup_append_iff]
      refine ⟨ih (by omega), by simp, ?_⟩
      intro x hx hy
      rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      simp only [List.mem_singleton] at hy
      have := hinj i n (by omega) (by omega) hy
      omega
  exact haux m (Nat.le_refl m)

private theorem sum_cyclic_shift (m : Nat) (hm : m ≥ 1) (f : Nat → Nat) (r : Nat) (hr : r < m) :
    ((List.range m).map (fun i => f ((r + m - i % m) % m))).sum =
      ((List.range m).map f).sum := by
  let g : Nat → Nat := fun i => (r + m - i % m) % m
  have hnd : ((List.range m).map g).Nodup := nodup_map_cyclic_shift m r hm hr
  have hbd : ∀ x ∈ (List.range m).map g, x < m := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    exact Nat.mod_lt _ hm
  have hlen : ((List.range m).map g).length = m := by simp
  have hfull := mem_of_nodup_length_eq_bound hnd hbd hlen
  have hperm : ((List.range m).map g).Perm (List.range m) := by
    apply perm_of_nodup_mutual hnd (List.nodup_range m)
    · intro x hx; rw [List.mem_range]; exact hbd x hx
    · intro x hx; rw [List.mem_range] at hx; exact hfull x hx
  have hmap_perm : (((List.range m).map g).map f).Perm ((List.range m).map f) := hperm.map f
  have heq_map : (List.range m).map (fun i => f (g i)) = ((List.range m).map g).map f := by
    rw [List.map_map]; rfl
  rw [heq_map]
  exact perm_sum_eq hmap_perm

theorem sum_mod_eq_weighted_range (m : Nat) (hm : m ≥ 1) (L : List Nat) :
    L.sum % m = ((List.range m).map (fun r => r * L.countP (fun x => decide (x % m = r)))).sum % m := by
  induction L with
  | nil =>
    simp only [List.sum_nil, Nat.zero_mod, List.countP_nil, Nat.mul_zero]
    have hz : ∀ F : List Nat, (F.map (fun _ => (0 : Nat))).sum = 0 := by
      intro F; induction F with | nil => simp | cons _ _ ih => simp [ih]
    rw [hz (List.range m), Nat.zero_mod]
  | cons x xs ih =>
    rw [List.sum_cons, Nat.add_mod, ih]
    have hsplit : (List.range m).map
        (fun r => r * (x :: xs).countP (fun y => decide (y % m = r))) =
        (List.range m).map (fun r =>
          r * xs.countP (fun y => decide (y % m = r)) + (if x % m = r then r else 0)) := by
      congr 1; ext r
      rw [List.countP_cons]
      by_cases hxr : x % m = r
      · simp [hxr, Nat.mul_add, Nat.mul_one]
      · simp [hxr]
    have hsum_add : ∀ (F : List Nat) (f g : Nat → Nat),
        (F.map (fun c => f c + g c)).sum = (F.map f).sum + (F.map g).sum := by
      intro F f g; induction F with | nil => simp | cons a t iha => simp [List.map_cons, List.sum_cons, iha]; omega
    rw [hsplit, hsum_add]
    have hsingle : ((List.range m).map (fun r => if x % m = r then r else 0)).sum = x % m := by
      have hmem : x % m ∈ List.range m := List.mem_range.mpr (Nat.mod_lt x hm)
      have hnd : (List.range m).Nodup := List.nodup_range m
      have haux : ∀ F : List Nat, x % m ∈ F → F.Nodup →
          (F.map (fun r => if x % m = r then r else 0)).sum = x % m := by
        intro F hrmem hFnd
        induction F with
        | nil => simp at hrmem
        | cons a t iha =>
          rw [List.nodup_cons] at hFnd
          rw [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hrmem with rfl | hr₀t
          · have ht0 : (t.map (fun r => if x % m = r then r else 0)).sum = 0 :=
              sum_map_ite_zero_of_not_mem (x % m) id t hFnd.1
            simp [ht0]
          · have hne : a ≠ x % m := fun h => hFnd.1 (h ▸ hr₀t)
            simp [Ne.symm hne, iha hr₀t hFnd.2]
      exact haux (List.range m) hmem hnd
    rw [hsingle, Nat.add_comm (x % m)]
    have hL := Nat.add_mod
      ((List.range m).map (fun r => r * xs.countP (fun y => decide (y % m = r)))).sum
      (x % m) m
    rw [Nat.mod_mod] at hL
    exact hL.symm

/-! ### Reusable Modulus-4 Extremal Class Helper -/

def baseProfile (m q j : Nat) : Nat :=
  if m ≤ 3 then (if j = 0 then q * m + 1 else if j = 1 then 1 else 0)
  else if m = 4 then (if j = 0 then 2 * q + 1 else if j = 1 then 1 else if j = 2 then 2 * q + 1 else 0)
  else (if j = 0 then q * m - 1 else if j = 1 then m - 1 else 0)

theorem mod4_shifted_profile_wsf {q s : Nat} {B : List Nat} (hBnd : B.Nodup)
    (hc : ∀ r < 4, B.countP (fun x => decide (x % 4 = r)) =
      baseProfile 4 q ((r + 4 - s % 4) % 4)) :
    IsWeaklySumFree 4 (4 * q + 1) B := by
  have hc0 := hc 0 (by omega)
  have hc1 := hc 1 (by omega)
  have hc2 := hc 2 (by omega)
  have hc3 := hc 3 (by omega)
  have hlen_sum : B.length =
      B.countP (fun x => decide (x % 4 = 0)) + B.countP (fun x => decide (x % 4 = 1)) +
      B.countP (fun x => decide (x % 4 = 2)) + B.countP (fun x => decide (x % 4 = 3)) := by
    have h := sum_filter_range_fin 4 (fun x => ⟨x % 4, Nat.mod_lt x (by omega)⟩) B
    have h1 : ((List.range 4).map (fun r =>
        (B.filter (fun x => decide ((⟨x % 4, Nat.mod_lt x (by omega)⟩ : Fin 4).val = r))).length)).sum =
        B.countP (fun x => decide (x % 4 = 0)) + B.countP (fun x => decide (x % 4 = 1)) +
        B.countP (fun x => decide (x % 4 = 2)) + B.countP (fun x => decide (x % 4 = 3)) := by
      simp [List.range_succ, length_filter_eq_countP]
      omega
    exact h.symm.trans h1
  have hsum_mod4 : B.sum % 4 =
      (0 * B.countP (fun x => decide (x % 4 = 0)) +
       1 * B.countP (fun x => decide (x % 4 = 1)) +
       2 * B.countP (fun x => decide (x % 4 = 2)) +
       3 * B.countP (fun x => decide (x % 4 = 3))) % 4 := by
    have h := sum_mod_eq_weighted_range 4 (by omega) B
    simp [List.range_succ] at h
    simpa [Nat.add_assoc] using h
  have hzero_mem : ∀ r₀ : Nat, B.countP (fun x => decide (x % 4 = r₀)) = 0 →
      ∀ x ∈ B, x % 4 ≠ r₀ := by
    intro r₀ hcz x hx hxr
    have hfilt : B.filter (fun y => decide (y % 4 = r₀)) = [] := by
      rw [← List.length_eq_zero, length_filter_eq_countP, hcz]
    have hx_in : x ∈ B.filter (fun y => decide (y % 4 = r₀)) :=
      List.mem_filter.mpr ⟨hx, decide_eq_true hxr⟩
    rw [hfilt] at hx_in
    simp at hx_in
  have hs_lt : s % 4 < 4 := Nat.mod_lt s (by omega)
  have hs_cases : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  rcases hs_cases with hs0 | hs1 | hs2 | hs3
  · have h0 : B.countP (fun x => decide (x % 4 = 0)) = 2 * q + 1 := by
      simpa [baseProfile, hs0] using hc0
    have h1 : B.countP (fun x => decide (x % 4 = 1)) = 1 := by
      simpa [baseProfile, hs0] using hc1
    have h2 : B.countP (fun x => decide (x % 4 = 2)) = 2 * q + 1 := by
      simpa [baseProfile, hs0] using hc2
    have h3 : B.countP (fun x => decide (x % 4 = 3)) = 0 := by
      simpa [baseProfile, hs0] using hc3
    have hBlen : B.length = 4 * q + 3 := by omega
    have h3z : ∀ x ∈ B, x % 4 ≠ 3 := hzero_mem 3 h3
    have hBres : ∀ x ∈ B, x % 4 = s % 4 ∨ x % 4 = (s + 1) % 4 ∨ x % 4 = (s + 2) % 4 := by
      intro x hx
      have hx4 : x % 4 < 4 := Nat.mod_lt x (by omega)
      have hne3 := h3z x hx
      have hmod1 : (s + 1) % 4 = 1 := by omega
      have hmod2 : (s + 2) % 4 = 2 := by omega
      rw [hs0, hmod1, hmod2]; omega
    have hcs1 : B.countP (fun x => decide (x % 4 = (s + 1) % 4)) = 1 := by
      have hmod1 : (s + 1) % 4 = 1 := by omega
      rw [hmod1]; exact h1
    have hsum4 : B.sum % 4 = (3 * s + 3) % 4 := by
      rw [hsum_mod4, h0, h1, h2, h3]
      have ha : 0 * (2 * q + 1) + 1 * 1 + 2 * (2 * q + 1) + 3 * 0 = 3 + q * 4 := by omega
      have hb : (3 * s + 3) % 4 = 3 := by omega
      rw [ha, Nat.add_mul_mod_self_right, hb]
    exact mod4_extremal_wsf hBnd hBlen hBres hcs1 hsum4
  · have h0 : B.countP (fun x => decide (x % 4 = 0)) = 0 := by
      simpa [baseProfile, hs1] using hc0
    have h1 : B.countP (fun x => decide (x % 4 = 1)) = 2 * q + 1 := by
      simpa [baseProfile, hs1] using hc1
    have h2 : B.countP (fun x => decide (x % 4 = 2)) = 1 := by
      simpa [baseProfile, hs1] using hc2
    have h3 : B.countP (fun x => decide (x % 4 = 3)) = 2 * q + 1 := by
      simpa [baseProfile, hs1] using hc3
    have hBlen : B.length = 4 * q + 3 := by omega
    have h0z : ∀ x ∈ B, x % 4 ≠ 0 := hzero_mem 0 h0
    have hBres : ∀ x ∈ B, x % 4 = s % 4 ∨ x % 4 = (s + 1) % 4 ∨ x % 4 = (s + 2) % 4 := by
      intro x hx
      have hx4 : x % 4 < 4 := Nat.mod_lt x (by omega)
      have hne0 := h0z x hx
      have hmod1 : (s + 1) % 4 = 2 := by omega
      have hmod2 : (s + 2) % 4 = 3 := by omega
      rw [hs1, hmod1, hmod2]; omega
    have hcs1 : B.countP (fun x => decide (x % 4 = (s + 1) % 4)) = 1 := by
      have hmod1 : (s + 1) % 4 = 2 := by omega
      rw [hmod1]; exact h2
    have hsum4 : B.sum % 4 = (3 * s + 3) % 4 := by
      rw [hsum_mod4, h0, h1, h2, h3]
      have ha : 0 * 0 + 1 * (2 * q + 1) + 2 * 1 + 3 * (2 * q + 1) = 2 + (2 * q + 1) * 4 := by omega
      have hb : (3 * s + 3) % 4 = 2 := by omega
      rw [ha, Nat.add_mul_mod_self_right, hb]
    exact mod4_extremal_wsf hBnd hBlen hBres hcs1 hsum4
  · have h0 : B.countP (fun x => decide (x % 4 = 0)) = 2 * q + 1 := by
      simpa [baseProfile, hs2] using hc0
    have h1 : B.countP (fun x => decide (x % 4 = 1)) = 0 := by
      simpa [baseProfile, hs2] using hc1
    have h2 : B.countP (fun x => decide (x % 4 = 2)) = 2 * q + 1 := by
      simpa [baseProfile, hs2] using hc2
    have h3 : B.countP (fun x => decide (x % 4 = 3)) = 1 := by
      simpa [baseProfile, hs2] using hc3
    have hBlen : B.length = 4 * q + 3 := by omega
    have h1z : ∀ x ∈ B, x % 4 ≠ 1 := hzero_mem 1 h1
    have hBres : ∀ x ∈ B, x % 4 = s % 4 ∨ x % 4 = (s + 1) % 4 ∨ x % 4 = (s + 2) % 4 := by
      intro x hx
      have hx4 : x % 4 < 4 := Nat.mod_lt x (by omega)
      have hne1 := h1z x hx
      have hmod1 : (s + 1) % 4 = 3 := by omega
      have hmod2 : (s + 2) % 4 = 0 := by omega
      rw [hs2, hmod1, hmod2]; omega
    have hcs1 : B.countP (fun x => decide (x % 4 = (s + 1) % 4)) = 1 := by
      have hmod1 : (s + 1) % 4 = 3 := by omega
      rw [hmod1]; exact h3
    have hsum4 : B.sum % 4 = (3 * s + 3) % 4 := by
      rw [hsum_mod4, h0, h1, h2, h3]
      have ha : 0 * (2 * q + 1) + 1 * 0 + 2 * (2 * q + 1) + 3 * 1 = 1 + (q + 1) * 4 := by omega
      have hb : (3 * s + 3) % 4 = 1 := by omega
      rw [ha, Nat.add_mul_mod_self_right, hb]
    exact mod4_extremal_wsf hBnd hBlen hBres hcs1 hsum4
  · have h0 : B.countP (fun x => decide (x % 4 = 0)) = 1 := by
      simpa [baseProfile, hs3] using hc0
    have h1 : B.countP (fun x => decide (x % 4 = 1)) = 2 * q + 1 := by
      simpa [baseProfile, hs3] using hc1
    have h2 : B.countP (fun x => decide (x % 4 = 2)) = 0 := by
      simpa [baseProfile, hs3] using hc2
    have h3 : B.countP (fun x => decide (x % 4 = 3)) = 2 * q + 1 := by
      simpa [baseProfile, hs3] using hc3
    have hBlen : B.length = 4 * q + 3 := by omega
    have h2z : ∀ x ∈ B, x % 4 ≠ 2 := hzero_mem 2 h2
    have hBres : ∀ x ∈ B, x % 4 = s % 4 ∨ x % 4 = (s + 1) % 4 ∨ x % 4 = (s + 2) % 4 := by
      intro x hx
      have hx4 : x % 4 < 4 := Nat.mod_lt x (by omega)
      have hne2 := h2z x hx
      have hmod1 : (s + 1) % 4 = 0 := by omega
      have hmod2 : (s + 2) % 4 = 1 := by omega
      rw [hs3, hmod1, hmod2]; omega
    have hcs1 : B.countP (fun x => decide (x % 4 = (s + 1) % 4)) = 1 := by
      have hmod1 : (s + 1) % 4 = 0 := by omega
      rw [hmod1]; exact h0
    have hsum4 : B.sum % 4 = (3 * s + 3) % 4 := by
      rw [hsum_mod4, h0, h1, h2, h3]
      have ha : 0 * 1 + 1 * (2 * q + 1) + 2 * 0 + 3 * (2 * q + 1) = (2 * q + 1) * 4 := by omega
      have hb : (3 * s + 3) % 4 = 0 := by omega
      rw [ha, Nat.mul_mod_left, hb]
    exact mod4_extremal_wsf hBnd hBlen hBres hcs1 hsum4

/-! ### Theorem B Part 2: Exact Formula When `m ∣ k` -/

private theorem sum_baseProfile (m q : Nat) (hm : m ≥ 2) (hq : q ≥ 1) :
    ((List.range m).map (baseProfile m q)).sum = extremalSize m (q * m + 1) := by
  have hsum_single_ite : ∀ (n v : Nat) (k₀ : Nat), k₀ < n →
      ((List.range n).map (fun j => if j = k₀ then v else 0)).sum = v := by
    intro n v k₀ hk₀
    induction n with
    | zero => omega
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, sum_append_eq]
      have hsing : [if n = k₀ then v else 0].sum = if n = k₀ then v else 0 := by simp
      rw [hsing]
      by_cases hkn : k₀ = n
      · subst hkn
        have hzero : ((List.range k₀).map (fun j => if j = k₀ then v else 0)).sum = 0 := by
          clear ih
          have haux : ∀ t : Nat, t ≤ k₀ → ((List.range t).map (fun j => if j = k₀ then v else 0)).sum = 0 := by
            intro t
            induction t with
            | zero => intro _; simp
            | succ t iht =>
              intro ht
              rw [List.range_succ, List.map_append, List.map_singleton, sum_append_eq]
              have hsing' : [if t = k₀ then v else 0].sum = if t = k₀ then v else 0 := by simp
              rw [hsing', iht (by omega)]
              have : t ≠ k₀ := by omega
              simp [this]
          exact haux k₀ (Nat.le_refl k₀)
        simp [hzero]
      · have hne : n ≠ k₀ := fun h => hkn h.symm
        simp [hne, ih (by omega)]
  have hsum_add : ∀ (F : List Nat) (f g : Nat → Nat),
      (F.map (fun j => f j + g j)).sum = (F.map f).sum + (F.map g).sum := by
    intro F f g; induction F with | nil => simp | cons a t ih => simp [List.map_cons, List.sum_cons, ih]; omega
  by_cases hm3 : m ≤ 3
  · have hfn : (List.range m).map (baseProfile m q) =
        (List.range m).map (fun j => (if j = 0 then q * m + 1 else 0) + (if j = 1 then 1 else 0)) := by
      congr 1; ext j
      dsimp [baseProfile]
      simp [hm3]
      split <;> split <;> omega
    rw [hfn, hsum_add, hsum_single_ite m (q * m + 1) 0 (by omega), hsum_single_ite m 1 1 (by omega)]
    dsimp [extremalSize, extremalExcess]
    simp [hm3]
  · by_cases hm4 : m = 4
    · subst hm4
      have hlist4 : List.range 4 = [0, 1, 2, 3] := rfl
      rw [hlist4]
      simp [baseProfile, extremalSize, extremalExcess]
      omega
    · have hm5 : m ≥ 5 := by omega
      have hfn : (List.range m).map (baseProfile m q) =
          (List.range m).map (fun j => (if j = 0 then q * m - 1 else 0) + (if j = 1 then m - 1 else 0)) := by
        congr 1; ext j
        dsimp [baseProfile]
        simp [hm3, hm4]
        split <;> split <;> omega
      rw [hfn, hsum_add, hsum_single_ite m (q * m - 1) 0 (by omega), hsum_single_ite m (m - 1) 1 (by omega)]
      dsimp [extremalSize, extremalExcess]
      simp [hm3, hm4]
      have hqm : q * m ≥ 5 := by have := Nat.mul_le_mul hq hm5; omega
      omega

private theorem two_res_of_cyclic_shift {m s x : Nat} (hm : m ≥ 2)
    (h01 : (x % m + m - s % m) % m = 0 ∨ (x % m + m - s % m) % m = 1) :
    x % m = s % m ∨ x % m = (s + 1) % m := by
  have hm1 : m ≥ 1 := by omega
  have hs_lt : s % m < m := Nat.mod_lt s hm1
  have hs_le : s % m ≤ m := Nat.le_of_lt hs_lt
  have hx_lt : x % m < m := Nat.mod_lt x hm1
  rcases h01 with h0 | h1
  · left
    have h1 : ((x % m + m - s % m) % m + s % m) % m = (0 + s % m) % m := by
      rw [h0]
    have hL : ((x % m + m - s % m) % m + s % m) % m = (x % m + m - s % m + s % m) % m := by
      have ha := Nat.add_mod (x % m + m - s % m) (s % m) m
      rw [Nat.mod_mod] at ha
      exact ha.symm
    have heq : x % m + m - s % m + s % m = x % m + m := by omega
    rw [hL, heq, Nat.add_mod_right, Nat.zero_add] at h1
    simp only [Nat.mod_mod] at h1
    exact h1
  · right
    have h2 : ((x % m + m - s % m) % m + s % m) % m = (1 + s % m) % m := by
      rw [h1]
    have hL : ((x % m + m - s % m) % m + s % m) % m = (x % m + m - s % m + s % m) % m := by
      have ha := Nat.add_mod (x % m + m - s % m) (s % m) m
      rw [Nat.mod_mod] at ha
      exact ha.symm
    have heq : x % m + m - s % m + s % m = x % m + m := by omega
    have hR : (1 + s % m) % m = (s + 1) % m := by
      calc
        (1 + s % m) % m = (s % m + 1 % m) % m := by
          rw [Nat.add_comm, Nat.mod_eq_of_lt (by omega : 1 < m)]
        _ = (s + 1) % m := (Nat.add_mod s 1 m).symm
    rw [hL, heq, Nat.add_mod_right, Nat.mod_eq_of_lt hx_lt, hR] at h2
    exact h2

private theorem cyclic_shift_zero {m : Nat} (hm : m ≥ 1) (s : Nat) :
    (s % m + m - s % m) % m = 0 := by
  have := Nat.mod_lt s hm
  have heq : s % m + m - s % m = m := by omega
  rw [heq, Nat.mod_self]

private theorem cyclic_shift_one {m : Nat} (hm : m ≥ 2) (s : Nat) :
    ((s + 1) % m + m - s % m) % m = 1 := by
  have hs_lt : s % m < m := Nat.mod_lt s (by omega)
  have h1 : (s + 1) % m + m - s % m = (1 + s) % m + (m - s % m) := by
    rw [Nat.add_comm s 1]; omega
  rw [h1, mod_add_sub_cancel_self 1 s m (by omega)]
  exact Nat.mod_eq_of_lt (by omega : 1 < m)

theorem ws_exact_dvd (m q s : Nat) (hm : m ≥ 2) (hq : q ≥ 1) (hs : s ≥ 1) :
    IsModularWeakSchur m (s * m) (q * m + 1) ((s * m) * extremalSize m (q * m + 1)) := by
  constructor
  · let k := s * m
    let M := extremalSize m (q * m + 1)
    let n := k * M
    have hk : k ≥ 1 := by have := Nat.mul_le_mul hs (by omega : m ≥ 1); omega
    let spec : Fin k → Fin m → Nat := fun c r => baseProfile m q ((r.val + m - c.val % m) % m)
    have hspec : ∀ r : Fin m,
        ((List.range k).map (fun i => if hi : i < k then spec ⟨i, hi⟩ r else 0)).sum =
        resCount n m r.val := by
      intro r
      have hfn : (List.range k).map (fun i => if hi : i < k then spec ⟨i, hi⟩ r else 0) =
          (List.range (s * m)).map (fun i => baseProfile m q ((r.val + m - i % m) % m)) := by
        rw [List.map_congr_left]
        intro i hi
        rw [List.mem_range] at hi
        simp [hi, spec]
      rw [hfn, sum_range_mul_period s m _ (fun i => by simp [Nat.add_mod_right])]
      rw [sum_cyclic_shift m (by omega) (baseProfile m q) r.val r.isLt]
      rw [sum_baseProfile m q hm hq]
      have hn_eq : n = (s * M) * m := by dsimp [n, k, M]; rw [Nat.mul_right_comm]
      rw [hn_eq, resCount_mul (s * M) m r.val (by omega) r.isLt]
    refine validColoring_of_residueSpec (by omega) hk spec hspec ?_
    intro c hcap
    let S : Nat → Prop := fun x => 1 ≤ x ∧ x ≤ n ∧ packColor (by omega) hk spec x = c
    have hpos_spec : ∀ x, S x → spec c ⟨x % m, Nat.mod_lt x (by omega)⟩ > 0 := by
      intro x hx
      exact Classical.byContradiction fun h0 => by
        have h0' : spec c ⟨x % m, Nat.mod_lt x (by omega)⟩ = 0 := by omega
        have hlen1 : ([x]).length ≤ spec c ⟨x % m, Nat.mod_lt x (by omega)⟩ :=
          hcap ⟨x % m, Nat.mod_lt x (by omega)⟩ [x] (by simp) (fun z hz => by
            simp only [List.mem_singleton] at hz; subst hz; exact ⟨hx, rfl⟩)
        rw [h0'] at hlen1; simp at hlen1
    by_cases hm3 : m ≤ 3
    · have hres : ∀ x, S x → x % m = c.val % m ∨ x % m = (c.val + 1) % m := by
        intro x hx
        have hpos := hpos_spec x hx
        dsimp [spec, baseProfile] at hpos
        simp only [hm3, ↓reduceIte] at hpos
        apply two_res_of_cyclic_shift (by omega)
        by_cases h0 : (x % m + m - c.val % m) % m = 0
        · exact Or.inl h0
        · by_cases h1 : (x % m + m - c.val % m) % m = 1
          · exact Or.inr h1
          · simp [h0, h1] at hpos
      have hcap0 : BoundedClassCount S (fun x => x % m = c.val % m) (q * m + 1) := by
        have hr0 : spec c ⟨c.val % m, Nat.mod_lt _ (by omega)⟩ = q * m + 1 := by
          dsimp [spec, baseProfile]
          rw [cyclic_shift_zero (by omega)]
          simp [hm3]
        have hcap0_spec := hcap ⟨c.val % m, Nat.mod_lt _ (by omega)⟩
        rw [hr0] at hcap0_spec
        exact hcap0_spec
      have hcap1 : BoundedClassCount S (fun x => x % m = (c.val + 1) % m) 1 := by
        have hr1 : spec c ⟨(c.val + 1) % m, Nat.mod_lt _ (by omega)⟩ = 1 := by
          dsimp [spec, baseProfile]
          rw [cyclic_shift_one hm]
          simp [hm3]
        have hcap1_spec := hcap ⟨(c.val + 1) % m, Nat.mod_lt _ (by omega)⟩
        rw [hr1] at hcap1_spec
        exact hcap1_spec
      exact twoClass_wsf_capOne hm hq hres hcap0 hcap1
    · by_cases hm4 : m = 4
      · subst hm4
        let B := (natRange1 n).filter (fun x => decide (packColor (by omega) hk spec x = c))
        have hBnd : B.Nodup := (natRange1_nodup n).filter _
        have hc_fn : ∀ r < 4, B.countP (fun x => decide (x % 4 = r)) =
            baseProfile 4 q ((r + 4 - c.val % 4) % 4) := by
          intro r hr
          exact packColor_class_countP (by omega) hk spec hspec c ⟨r, hr⟩
        have hBwsf := mod4_shifted_profile_wsf hBnd hc_fn
        intro hsol
        apply hBwsf
        rcases hsol with ⟨X, y, hXlen, hyXnd, hyXsub, hXsum⟩
        refine ⟨X, y, by omega, hyXnd, fun a ha => ?_, hXsum⟩
        have haS := hyXsub a ha
        rw [List.mem_filter]
        exact ⟨mem_natRange1_iff.mpr ⟨haS.1, haS.2.1⟩, decide_eq_true haS.2.2⟩
      · have hm5 : m ≥ 5 := by omega
        have hres : ∀ x, S x → x % m = c.val % m ∨ x % m = (c.val + 1) % m := by
          intro x hx
          have hpos := hpos_spec x hx
          dsimp [spec, baseProfile] at hpos
          simp only [hm3, ↓reduceIte, hm4] at hpos
          apply two_res_of_cyclic_shift (by omega)
          by_cases h0 : (x % m + m - c.val % m) % m = 0
          · exact Or.inl h0
          · by_cases h1 : (x % m + m - c.val % m) % m = 1
            · exact Or.inr h1
            · simp [h0, h1] at hpos
        have hcap0 : BoundedClassCount S (fun x => x % m = c.val % m) (q * m - 1) := by
          have hr0 : spec c ⟨c.val % m, Nat.mod_lt _ (by omega)⟩ = q * m - 1 := by
            dsimp [spec, baseProfile]
            rw [cyclic_shift_zero (by omega)]
            simp [hm3, hm4]
          have hcap0_spec := hcap ⟨c.val % m, Nat.mod_lt _ (by omega)⟩
          rw [hr0] at hcap0_spec
          exact hcap0_spec
        have hcap1 : BoundedClassCount S (fun x => x % m = (c.val + 1) % m) (1 * m - 1) := by
          have hr1 : spec c ⟨(c.val + 1) % m, Nat.mod_lt _ (by omega)⟩ = 1 * m - 1 := by
            dsimp [spec, baseProfile]
            rw [cyclic_shift_one hm]
            simp [hm3, hm4]
          have hcap1_spec := hcap ⟨(c.val + 1) % m, Nat.mod_lt _ (by omega)⟩
          rw [hr1] at hcap1_spec
          exact hcap1_spec
        exact twoClass_wsf_split hm hq hq (by omega) (by omega) hres hcap0 hcap1
  · exact not_hasValidColoring_of_extremal m (s * m) q _ hm
      (by have := Nat.mul_le_mul hs (by omega : m ≥ 1); omega) hq (Nat.le_refl _)

/-! ### Theorem B Part 3: Even Modulus `m = 2 * t ≥ 6`, Odd `q = 2 * r + 1`, `t ∣ k` -/

theorem ws_exact_half_even (t r s : Nat) (ht : t ≥ 3) (hs : s ≥ 1) :
    IsModularWeakSchur (2 * t) (s * t) ((2 * r + 1) * (2 * t) + 1)
      ((s * t) * extremalSize (2 * t) ((2 * r + 1) * (2 * t) + 1)) := by
  let m := 2 * t
  let q := 2 * r + 1
  let k := s * t
  let M := extremalSize m (q * m + 1)
  let n := k * M
  have hm : m ≥ 6 := by omega
  have hq : q ≥ 1 := by omega
  have hk : k ≥ 1 := by have := Nat.mul_le_mul hs (by omega : t ≥ 1); omega
  constructor
  · let cap := (r + 1) * m - 1
    let spec : Fin k → Fin m → Nat := fun c res =>
      if res.val = 2 * (c.val % t) ∨ res.val = 2 * (c.val % t) + 1 then cap else 0
    have hspec : ∀ res : Fin m,
        ((List.range k).map (fun i => if hi : i < k then spec ⟨i, hi⟩ res else 0)).sum =
        resCount n m res.val := by
      intro res
      have hfn : (List.range k).map (fun i => if hi : i < k then spec ⟨i, hi⟩ res else 0) =
          (List.range (s * t)).map (fun i =>
            if res.val = 2 * (i % t) ∨ res.val = 2 * (i % t) + 1 then cap else 0) := by
        rw [List.map_congr_left]
        intro i hi
        rw [List.mem_range] at hi
        simp [hi, spec]
      rw [hfn, sum_range_mul_period s t _ (fun i => by simp [Nat.add_mod_right])]
      have hsingle : ((List.range t).map (fun i =>
          if res.val = 2 * (i % t) ∨ res.val = 2 * (i % t) + 1 then cap else 0)).sum = cap := by
        let j₀ := res.val / 2
        have hj₀ : j₀ < t := by have := res.isLt; omega
        have hmap_ite : (List.range t).map (fun i =>
            if res.val = 2 * (i % t) ∨ res.val = 2 * (i % t) + 1 then cap else 0) =
            (List.range t).map (fun i => if i = j₀ then cap else 0) := by
          rw [List.map_congr_left]
          intro i hi
          rw [List.mem_range] at hi
          rw [Nat.mod_eq_of_lt hi]
          have hiff : (res.val = 2 * i ∨ res.val = 2 * i + 1) ↔ i = j₀ := by omega
          by_cases h : i = j₀
          · have h' := hiff.mpr h; rw [if_pos h', if_pos h]
          · have h' : ¬ (res.val = 2 * i ∨ res.val = 2 * i + 1) := fun hx => h (hiff.mp hx)
            rw [if_neg h', if_neg h]
        rw [hmap_ite]
        have hsum_single_ite : ∀ (len v k₀ : Nat), k₀ < len →
            ((List.range len).map (fun j => if j = k₀ then v else 0)).sum = v := by
          intro len v k₀ hk₀
          induction len with
          | zero => omega
          | succ len ih =>
            rw [List.range_succ, List.map_append, List.map_singleton, sum_append_eq]
            have hsing : [if len = k₀ then v else 0].sum = if len = k₀ then v else 0 := by simp
            rw [hsing]
            by_cases hkn : k₀ = len
            · subst hkn
              have hzero : ((List.range k₀).map (fun j => if j = k₀ then v else 0)).sum = 0 := by
                clear ih
                have haux : ∀ u : Nat, u ≤ k₀ →
                    ((List.range u).map (fun j => if j = k₀ then v else 0)).sum = 0 := by
                  intro u
                  induction u with
                  | zero => intro _; simp
                  | succ u ihu =>
                    intro hu
                    rw [List.range_succ, List.map_append, List.map_singleton, sum_append_eq]
                    have hsing' : [if u = k₀ then v else 0].sum = if u = k₀ then v else 0 := by simp
                    rw [hsing', ihu (by omega)]
                    have : u ≠ k₀ := by omega
                    simp [this]
                exact haux k₀ (Nat.le_refl k₀)
              simp [hzero]
            · have hne : len ≠ k₀ := fun h => hkn h.symm
              simp [hne, ih (by omega)]
        exact hsum_single_ite t cap j₀ hj₀
      rw [hsingle]
      have hM_eq : M = 2 * cap := by
        dsimp [M, extremalSize, extremalExcess, cap, q]
        have hnot3 : ¬ m ≤ 3 := by omega
        have hnot4 : m ≠ 4 := by omega
        simp only [hnot3, ↓reduceIte, hnot4]
        have h1 : (2 * r + 1) * m = 2 * (r * m) + m := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        have h2 : (r + 1) * m = r * m + m := by
          rw [Nat.add_mul, Nat.one_mul]
        rw [h1, h2]
        have hrm : r * m + m ≥ 6 := by omega
        omega
      have hn_eq : n = (s * cap) * m := by
        dsimp [n, k]
        rw [hM_eq]
        have hm2t : 2 * t = m := rfl
        calc
          s * t * (2 * cap) = s * (t * (2 * cap)) := Nat.mul_assoc s t (2 * cap)
          _ = s * (2 * t * cap) := by rw [Nat.mul_left_comm t 2 cap, Nat.mul_assoc]
          _ = s * (m * cap) := by rw [hm2t]
          _ = s * (cap * m) := by rw [Nat.mul_comm m cap]
          _ = s * cap * m := (Nat.mul_assoc s cap m).symm
      rw [hn_eq, resCount_mul (s * cap) m res.val (by omega) res.isLt]
    refine validColoring_of_residueSpec (by omega) hk spec hspec ?_
    intro c hcap
    let S : Nat → Prop := fun x => 1 ≤ x ∧ x ≤ n ∧ packColor (by omega) hk spec x = c
    let s₀ := 2 * (c.val % t)
    have hs₀_lt : s₀ + 1 < m := by
      have := Nat.mod_lt c.val (by omega : 0 < t)
      omega
    have hres : ∀ x, S x → x % m = s₀ % m ∨ x % m = (s₀ + 1) % m := by
      intro x hx
      have hpos : spec c ⟨x % m, Nat.mod_lt x (by omega)⟩ > 0 := by
        exact Classical.byContradiction fun h0 => by
          have h0' : spec c ⟨x % m, Nat.mod_lt x (by omega)⟩ = 0 := by omega
          have hlen1 : ([x]).length ≤ spec c ⟨x % m, Nat.mod_lt x (by omega)⟩ :=
            hcap ⟨x % m, Nat.mod_lt x (by omega)⟩ [x] (by simp) (fun z hz => by
              simp only [List.mem_singleton] at hz; subst hz; exact ⟨hx, rfl⟩)
          rw [h0'] at hlen1; simp at hlen1
      dsimp [spec] at hpos
      rw [Nat.mod_eq_of_lt (by omega : s₀ < m), Nat.mod_eq_of_lt hs₀_lt]
      by_cases hmatch : x % m = s₀ ∨ x % m = s₀ + 1
      · exact hmatch
      · simp [s₀, hmatch] at hpos
    have hcap0 : BoundedClassCount S (fun x => x % m = s₀ % m) ((r + 1) * m - 1) := by
      have hval : spec c ⟨s₀, by omega⟩ = cap := by simp [spec, s₀]
      rw [← show cap = (r + 1) * m - 1 from rfl, ← hval]
      have heq_fn : (fun x => x % m = s₀ % m) = (fun x => x % m = s₀) := by
        ext x; rw [Nat.mod_eq_of_lt (by omega : s₀ < m)]
      rw [heq_fn]
      exact hcap ⟨s₀, by omega⟩
    have hcap1 : BoundedClassCount S (fun x => x % m = (s₀ + 1) % m) ((r + 1) * m - 1) := by
      have hval : spec c ⟨s₀ + 1, hs₀_lt⟩ = cap := by simp [spec, s₀]
      rw [← show cap = (r + 1) * m - 1 from rfl, ← hval]
      have heq_fn : (fun x => x % m = (s₀ + 1) % m) = (fun x => x % m = s₀ + 1) := by
        ext x; rw [Nat.mod_eq_of_lt hs₀_lt]
      rw [heq_fn]
      exact hcap ⟨s₀ + 1, hs₀_lt⟩
    exact twoClass_wsf_split (by omega : 2 * t ≥ 2) hq (by omega) (by omega) (by dsimp [q]; omega) hres hcap0 hcap1
  · exact not_hasValidColoring_of_extremal m k q _ (by omega) hk hq (Nat.le_refl _)

/-! ### Theorem B Part 4: Base Case `l = 1` -/

theorem ws_exact_l_one (m k : Nat) (hm : m ≥ 1) (hk : k ≥ 1) :
    IsModularWeakSchur m k 1 (k * m) := by
  constructor
  · let spec : Fin k → Fin m → Nat := fun _ _ => 1
    have hspec : ∀ r : Fin m,
        ((List.range k).map (fun i => if hi : i < k then spec ⟨i, hi⟩ r else 0)).sum =
        resCount (k * m) m r.val := by
      intro r
      have hfn : (List.range k).map (fun i => if hi : i < k then spec ⟨i, hi⟩ r else 0) =
          (List.range k).map (fun _ => 1) := by
        rw [List.map_congr_left]
        intro i hi
        rw [List.mem_range] at hi
        simp [hi, spec]
      rw [hfn, map_range_sum_eq_const_mul, Nat.mul_one, resCount_mul k m r.val hm r.isLt]
    refine validColoring_of_residueSpec hm hk spec hspec ?_
    intro c hcap ⟨X, y, hXlen, hyXnd, hyXsub, hXsum⟩
    cases X with
    | nil => simp at hXlen
    | cons x xs =>
      cases xs with
      | cons _ _ => simp at hXlen
      | nil =>
        have hsing : [x].sum = x := by simp
        rw [hsing] at hXsum
        let r : Fin m := ⟨x % m, Nat.mod_lt x hm⟩
        have hlen2 : ([y, x]).length ≤ spec c r := by
          apply hcap r [y, x] hyXnd
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz1
          · exact ⟨hyXsub z (List.mem_cons_self _ _), hXsum.symm⟩
          · rcases List.mem_cons.mp hz1 with rfl | hz2
            · exact ⟨hyXsub z (List.mem_cons_of_mem _ (List.mem_cons_self _ _)), rfl⟩
            · simp at hz2
        dsimp [spec] at hlen2
        simp at hlen2
  · intro ⟨χ, hχ⟩
    let M1 := (natRange1 (k * m + 1)).filter (fun x => decide (x % m = 1 % m))
    have hM1_nd : M1.Nodup := (natRange1_nodup _).filter _
    have hM1_len : M1.length = k + 1 := by
      dsimp [M1]
      rw [length_filter_eq_countP]
      change resCount (k * m + 1) m (1 % m) = k + 1
      rw [resCount_formula (k * m + 1) m (1 % m) hm (Nat.mod_lt _ hm)]
      by_cases hm1 : m = 1
      · subst hm1; simp
      · have hm2 : m ≥ 2 := by omega
        have hdiv : (k * m + 1) / m = k := by
          rw [Nat.add_comm (k * m) 1, Nat.add_mul_div_right _ _ hm,
              Nat.div_eq_of_lt (by omega : 1 < m), Nat.zero_add]
        have hmod : (k * m + 1) % m = 1 := by
          rw [Nat.add_comm (k * m) 1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : 1 < m)]
        rw [hdiv, hmod, Nat.mod_eq_of_lt (by omega : 1 < m)]
        simp
    have hsum : ((List.range k).map (fun c => (M1.filter (fun x => decide ((χ x).val = c))).length)).sum =
        k + 1 :=
      (sum_filter_range_fin k χ M1).trans hM1_len
    have hge : ((List.range k).map (fun c => (M1.filter (fun x => decide ((χ x).val = c))).length)).sum ≥
        (List.range k).length * 1 + 1 := by
      rw [hsum, List.length_range, Nat.mul_one]
      omega
    rcases pigeonhole_list_sum (List.range k)
        (fun c => (M1.filter (fun x => decide ((χ x).val = c))).length) 1 hge with ⟨c, hc_mem, hclen⟩
    have hck : c < k := List.mem_range.mp hc_mem
    match hL_eq : M1.filter (fun x => decide ((χ x).val = c)) with
    | [] =>
      rw [hL_eq] at hclen
      simp at hclen
    | [_] =>
      rw [hL_eq] at hclen
      simp at hclen
    | y :: x :: L2 =>
      have hLnd : (y :: x :: L2).Nodup := hL_eq ▸ (hM1_nd.filter _)
      rw [List.nodup_cons] at hLnd
      have hy_mem : y ∈ M1.filter (fun z => decide ((χ z).val = c)) := by
        rw [hL_eq]; exact List.mem_cons_self _ _
      have hx_mem : x ∈ M1.filter (fun z => decide ((χ z).val = c)) := by
        rw [hL_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
      rw [List.mem_filter] at hy_mem hx_mem
      have hyM1 := hy_mem.1; have hyc : χ y = ⟨c, hck⟩ := Fin.ext (decide_eq_true_iff.mp hy_mem.2)
      have hxM1 := hx_mem.1; have hxc : χ x = ⟨c, hck⟩ := Fin.ext (decide_eq_true_iff.mp hx_mem.2)
      dsimp [M1] at hyM1 hxM1
      rw [List.mem_filter] at hyM1 hxM1
      have hy_rng := mem_natRange1_iff.mp hyM1.1
      have hx_rng := mem_natRange1_iff.mp hxM1.1
      have hy_mod : y % m = 1 % m := decide_eq_true_iff.mp hyM1.2
      have hx_mod : x % m = 1 % m := decide_eq_true_iff.mp hxM1.2
      apply hχ ⟨c, hck⟩
      refine ⟨[x], y, rfl, ?_, ?_, ?_⟩
      · rw [List.nodup_cons]
        exact ⟨fun h => hLnd.1 (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h))), by simp⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha1
        · exact ⟨hy_rng.1, hy_rng.2, hyc⟩
        · rcases List.mem_cons.mp ha1 with rfl | ha2
          · exact ⟨hx_rng.1, hx_rng.2, hxc⟩
          · simp at ha2
      · have hsing : [x].sum = x := by simp
        rw [hsing]
        exact hx_mod.trans hy_mod.symm

end ModularWeakSchur
