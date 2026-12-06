import ModularWeakSchur.EGZ

/-!
# Theorem A: Exact Congruent Extremal Size `M_m(l)`

This module proves Theorem A in full generality for all `m ≥ 2` and `l = q * m + 1` (`q ≥ 1`):
1. `extremal_upper`: every `Nodup` list of length `≥ extremalSize m (q * m + 1) + 1`
   contains a weak `(q * m + 1)`-Schur solution modulo `m`.
2. Reusable weakly sum-free lower-bound lemmas (`twoClass_wsf_split`,
   `twoClass_wsf_capOne`, `mod4_sol_iff_dual`, `mod4_extremal_wsf`,
   `mod4_balanced_wsf`).
3. `extremal_lower`: existence of a weakly `(q * m + 1)`-sum-free `Nodup` list
   modulo `m` of exact length `extremalSize m (q * m + 1)`.
-/

namespace ModularWeakSchur

/-! ### Reusable List & Modular Arithmetic Helpers -/

theorem sum_append_eq (A B : List Nat) : (A ++ B).sum = A.sum + B.sum := by
  induction A with
  | nil => simp
  | cons a t ih => simp [List.sum_cons, ih, Nat.add_assoc]

theorem countP_append_eq {α : Type} (p : α → Bool) (A B : List α) :
    (A ++ B).countP p = A.countP p + B.countP p := by
  induction A with
  | nil => simp
  | cons a t ih =>
    simp only [List.cons_append, List.countP_cons, ih]
    omega

theorem length_filter_eq_countP {α : Type} (p : α → Bool) (L : List α) :
    (L.filter p).length = L.countP p := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.countP_cons]
    cases p a <;> simp [ih]

theorem nodup_append_iff {α : Type} {A B : List α} :
    (A ++ B).Nodup ↔ A.Nodup ∧ B.Nodup ∧ (∀ x ∈ A, x ∉ B) := by
  induction A with
  | nil => simp
  | cons a t ih =>
    rw [List.cons_append, List.nodup_cons, List.nodup_cons, ih]
    constructor
    · rintro ⟨hna, hta, htb, hdisj⟩
      refine ⟨⟨fun h => hna (List.mem_append_left B h), hta⟩, htb, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact fun hxB => hna (List.mem_append_right t hxB)
      · exact hdisj x hxt
    · rintro ⟨⟨hnat, hta⟩, htb, hdisj⟩
      refine ⟨?_, hta, htb, fun x hxt => hdisj x (List.mem_cons_of_mem a hxt)⟩
      intro hmem
      rcases List.mem_append.mp hmem with hat | haB
      · exact hnat hat
      · exact hdisj a (List.mem_cons_self a t) haB

theorem nodup_append_disjoint {α : Type} {A B : List α}
    (hnd : (A ++ B).Nodup) : ∀ x ∈ A, x ∉ B :=
  (nodup_append_iff.mp hnd).2.2

theorem nodup_of_perm {α : Type} {A B : List α}
    (hperm : A.Perm B) (hnd : A.Nodup) : B.Nodup :=
  (hperm.nodup_iff).mp hnd

private theorem mem_erase_ne_of_nodup {α : Type} [DecidableEq α] {W : List α}
    (hnd : W.Nodup) {a x : α} (hx : x ∈ W.erase a) : x ≠ a := by
  induction W with
  | nil => simp at hx
  | cons w ws ih =>
    rw [List.nodup_cons] at hnd
    rw [List.erase_cons] at hx
    split at hx
    case isTrue hwa =>
      have hweq : w = a := beq_iff_eq.mp hwa
      subst hweq
      intro hxa
      exact hnd.1 (hxa ▸ hx)
    case isFalse hwa =>
      have hwne : w ≠ a := fun h => hwa (beq_iff_eq.mpr h)
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hwne
      · exact ih hnd.2 hx'

private theorem nodup_map_erase {α β : Type} [DecidableEq α] (f : α → β)
    {W : List α} (a : α) (hnd : (W.map f).Nodup) :
    ((W.erase a).map f).Nodup := by
  induction W with
  | nil => simp
  | cons w ws ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.erase_cons]
    split
    · exact hnd.2
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨x, hx, hfx⟩
      have hx_ws : x ∈ ws := List.mem_of_mem_erase hx
      exact hnd.1 (List.mem_map.mpr ⟨x, hx_ws, hfx⟩)

theorem perm_of_nodup_mutual {L₁ L₂ : List Nat} (h1nd : L₁.Nodup) (h2nd : L₂.Nodup)
    (h12 : ∀ x ∈ L₁, x ∈ L₂) (h21 : ∀ x ∈ L₂, x ∈ L₁) : L₁.Perm L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => exact List.Perm.refl _
    | cons a _ => exact absurd (h21 a (List.mem_cons_self _ _)) (List.not_mem_nil _)
  | cons a t ih =>
    rw [List.nodup_cons] at h1nd
    have haL₂ : a ∈ L₂ := h12 a (List.mem_cons_self _ _)
    have hpermL₂ : L₂.Perm (a :: L₂.erase a) := List.perm_cons_erase haL₂
    have hnd_er : (L₂.erase a).Nodup := h2nd.erase a
    have ht_sub : ∀ x ∈ t, x ∈ L₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => h1nd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (h12 x (List.mem_cons_of_mem _ hx))
    have her_sub : ∀ x ∈ L₂.erase a, x ∈ t := by
      intro x hx
      have hne : x ≠ a := mem_erase_ne_of_nodup h2nd hx
      have hxL₂ : x ∈ L₂ := List.mem_of_mem_erase hx
      rcases List.mem_cons.mp (h21 x hxL₂) with rfl | hxt
      · exact absurd rfl hne
      · exact hxt
    exact (List.Perm.cons a (ih h1nd.2 hnd_er ht_sub her_sub)).trans hpermL₂.symm

theorem mod_add_sub_cancel_self (x c m : Nat) (hm : 0 < m) :
    ((x + c) % m + (m - c % m)) % m = x % m := by
  have h1 : ((x + c) % m + (m - c % m)) % m = (x + c + (m - c % m)) % m := by
    calc ((x + c) % m + (m - c % m)) % m
        = ((x + c) % m % m + (m - c % m) % m) % m := Nat.add_mod ((x + c) % m) (m - c % m) m
      _ = ((x + c) % m + (m - c % m) % m) % m := by rw [Nat.mod_mod]
      _ = (x + c + (m - c % m)) % m := (Nat.add_mod (x + c) (m - c % m) m).symm
  have hcm : c % m ≤ m := Nat.le_of_lt (Nat.mod_lt c hm)
  have hdm := Nat.div_add_mod c m
  have heq : x + c + (m - c % m) = x + (c / m + 1) * m := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (c / m) m]
    omega
  rw [h1, heq, Nat.add_mul_mod_self_right]

theorem mod_cancel_left (a b c m : Nat) (hm : 0 < m)
    (h : (a + b) % m = (a + c) % m) : b % m = c % m := by
  have h1 := congrArg (fun t => (t + (m - a % m)) % m) h
  dsimp only at h1
  have hba : a + b = b + a := Nat.add_comm a b
  have hca : a + c = c + a := Nat.add_comm a c
  rw [hba, hca] at h1
  rw [mod_add_sub_cancel_self b a m hm, mod_add_sub_cancel_self c a m hm] at h1
  exact h1

private theorem mod_succ_ne_self (s m : Nat) (hm : m ≥ 2) : (s + 1) % m ≠ s % m := by
  intro h
  have h1 : (s % m + 1) % m = s % m := by
    have hadd : (s + 1) % m = (s % m + 1 % m) % m := Nat.add_mod s 1 m
    rw [Nat.mod_eq_of_lt (by omega : 1 < m)] at hadd
    exact hadd.symm.trans h
  have hlt : s % m < m := Nat.mod_lt s (by omega)
  by_cases hs : s % m + 1 < m
  · rw [Nat.mod_eq_of_lt hs] at h1; omega
  · have heq : s % m + 1 = m := by omega
    rw [heq, Nat.mod_self] at h1; omega

private theorem div_le_div_right_nat {a b m : Nat} (hle : a ≤ b) : a / m ≤ b / m := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    exact Classical.byContradiction fun hnot => by
      have hgt : b / m + 1 ≤ a / m := by omega
      have h1 : m * (b / m + 1) ≤ m * (a / m) := Nat.mul_le_mul_left m hgt
      have hda := Nat.div_add_mod a m
      have hdb := Nat.div_add_mod b m
      have hmb : m * (b / m + 1) = m * (b / m) + m := by rw [Nat.mul_add, Nat.mul_one]
      have hmodb : b % m < m := Nat.mod_lt b hm
      omega

private theorem exists_distinct_same_mod_of_not_nodup {m : Nat} {W : List Nat}
    (hnd : W.Nodup) (hnot : ¬ (W.map (· % m)).Nodup) :
    ∃ w₁ w₂ : Nat, w₁ ≠ w₂ ∧ w₁ ∈ W ∧ w₂ ∈ W ∧ w₁ % m = w₂ % m := by
  induction W with
  | nil => simp at hnot
  | cons w W' ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons] at hnot
    by_cases hmem : w % m ∈ W'.map (· % m)
    · rcases List.mem_map.mp hmem with ⟨w₂, hw₂, hmod⟩
      have hne : w ≠ w₂ := fun heq => hnd.1 (heq ▸ hw₂)
      exact ⟨w, w₂, hne, List.mem_cons_self _ _, List.mem_cons_of_mem _ hw₂, hmod.symm⟩
    · have hnot' : ¬ (W'.map (· % m)).Nodup := fun h => hnot ⟨hmem, h⟩
      rcases ih hnd.2 hnot' with ⟨w₁, w₂, hne, hw₁, hw₂, hmod⟩
      exact ⟨w₁, w₂, hne, List.mem_cons_of_mem _ hw₁, List.mem_cons_of_mem _ hw₂, hmod⟩

private theorem add_sub_mod_cancel_left (a b z m : Nat) (hm : 0 < m)
    (h : (a + b + (m - z % m)) % m = a % m) : b % m = z % m := by
  have hz_le : z % m ≤ m := Nat.le_of_lt (Nat.mod_lt z hm)
  have h1 : ((a + b + (m - z % m)) + z % m) % m = (a + z % m) % m := by
    rw [Nat.add_mod (a + b + (m - z % m)), h, ← Nat.add_mod a]
  have heq : a + b + (m - z % m) + z % m = a + b + m := by omega
  rw [heq, Nat.add_mod_right] at h1
  have h2 := mod_cancel_left a b (z % m) m hm h1
  rwa [Nat.mod_mod] at h2

private theorem mod_eq_sub_cancel {u v z m : Nat} (hm : 0 < m)
    (h : (u + (m - z % m)) % m = (v + (m - z % m)) % m) : u % m = v % m := by
  have hplus : ((u + (m - z % m)) + z % m) % m = ((v + (m - z % m)) + z % m) % m := by
    rw [Nat.add_mod (u + (m - z % m)), h, ← Nat.add_mod (v + (m - z % m))]
  have hz_le : z % m ≤ m := Nat.le_of_lt (Nat.mod_lt z hm)
  have hu_eq : (u + (m - z % m)) + z % m = u + m := by omega
  have hv_eq : (v + (m - z % m)) + z % m = v + m := by omega
  rw [hu_eq, hv_eq, Nat.add_mod_right, Nat.add_mod_right] at hplus
  exact hplus

private theorem affine_eq_of_mod_eq (w₁ w₂ z m : Nat) (hm : 0 < m)
    (hmod : w₂ % m = z % m) : (w₁ + w₂ + (m - z % m)) % m = w₁ % m := by
  have hz_le : z % m ≤ m := Nat.le_of_lt (Nat.mod_lt z hm)
  have hdm := Nat.div_add_mod w₂ m
  have heq : w₁ + w₂ + (m - z % m) = w₁ + (w₂ / m + 1) * m := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (w₂ / m) m]
    omega
  rw [heq, Nat.add_mul_mod_self_right]

private theorem nodup_map_affine {m w₁ z : Nat} (hm : 0 < m) {W₁ : List Nat}
    (hnd : (W₁.map (· % m)).Nodup) :
    (W₁.map (fun w₂ => (w₁ + w₂ + (m - z % m)) % m)).Nodup := by
  induction W₁ with
  | nil => simp
  | cons u us ih =>
    rw [List.map_cons, List.nodup_cons] at hnd ⊢
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨v, hv, heq⟩
    have heq' : (w₁ + (v + (m - z % m))) % m = (w₁ + (u + (m - z % m))) % m := by
      simpa only [Nat.add_assoc] using heq
    have heq1 : (v + (m - z % m)) % m = (u + (m - z % m)) % m :=
      mod_cancel_left w₁ (v + (m - z % m)) (u + (m - z % m)) m hm heq'
    have huv : v % m = u % m := mod_eq_sub_cancel hm heq1
    exact hnd.1 (List.mem_map.mpr ⟨v, hv, huv⟩)

private theorem two_in_of_nearly_full {m : Nat} {R U : List Nat}
    (hRnd : R.Nodup) (hRbd : ∀ r ∈ R, r < m) (hRlen : R.length ≥ m - 1)
    (hUnd : U.Nodup) (hUbd : ∀ u ∈ U, u < m) (hUlen : U.length ≥ 3) :
    ∃ u₁ u₂ : Nat, u₁ ≠ u₂ ∧ u₁ ∈ U ∧ u₂ ∈ U ∧ u₁ ∈ R ∧ u₂ ∈ R := by
  have hnot2 : ¬ ∃ a b : Nat, a ≠ b ∧ a ∈ U ∧ b ∈ U ∧ a ∉ R ∧ b ∉ R := by
    intro ⟨a, b, hab, haU, hbU, haR, hbR⟩
    have hnd' : (a :: b :: R).Nodup := by
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, hbR, hRnd⟩
      intro h
      rcases List.mem_cons.mp h with heq | h'
      · exact hab heq
      · exact haR h'
    have hsub : ∀ x ∈ a :: b :: R, x ∈ List.range m := by
      intro x hx
      rw [List.mem_range]
      rcases List.mem_cons.mp hx with rfl | hx1
      · exact hUbd x haU
      · rcases List.mem_cons.mp hx1 with rfl | hxR
        · exact hUbd x hbU
        · exact hRbd x hxR
    have hle := nodup_length_le_of_subset hnd' hsub
    rw [List.length_cons, List.length_cons, List.length_range] at hle
    omega
  cases U with
  | nil => simp at hUlen
  | cons u₀ U1 =>
    cases U1 with
    | nil => simp at hUlen
    | cons u₁ U2 =>
      cases U2 with
      | nil => simp at hUlen
      | cons u₂ U3 =>
        rw [List.nodup_cons, List.nodup_cons] at hUnd
        have h01 : u₀ ≠ u₁ := fun h => hUnd.1 (h ▸ List.mem_cons_self _ _)
        have h02 : u₀ ≠ u₂ := fun h => hUnd.1 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self _ _))
        have h12 : u₁ ≠ u₂ := fun h => hUnd.2.1 (h ▸ List.mem_cons_self _ _)
        have hu₀ : u₀ ∈ u₀ :: u₁ :: u₂ :: U3 := List.mem_cons_self _ _
        have hu₁ : u₁ ∈ u₀ :: u₁ :: u₂ :: U3 := List.mem_cons_of_mem _ (List.mem_cons_self _ _)
        have hu₂ : u₂ ∈ u₀ :: u₁ :: u₂ :: U3 :=
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
        by_cases h0R : u₀ ∈ R <;> by_cases h1R : u₁ ∈ R <;> by_cases h2R : u₂ ∈ R
        · exact ⟨u₀, u₁, h01, hu₀, hu₁, h0R, h1R⟩
        · exact ⟨u₀, u₁, h01, hu₀, hu₁, h0R, h1R⟩
        · exact ⟨u₀, u₂, h02, hu₀, hu₂, h0R, h2R⟩
        · exact absurd ⟨u₁, u₂, h12, hu₁, hu₂, h1R, h2R⟩ hnot2
        · exact ⟨u₁, u₂, h12, hu₁, hu₂, h1R, h2R⟩
        · exact absurd ⟨u₀, u₂, h02, hu₀, hu₂, h0R, h2R⟩ hnot2
        · exact absurd ⟨u₀, u₁, h01, hu₀, hu₁, h0R, h1R⟩ hnot2
        · exact absurd ⟨u₀, u₁, h01, hu₀, hu₁, h0R, h1R⟩ hnot2

private theorem exists_mod_ne_of_nodup_two {m z : Nat} {L : List Nat}
    (hnd : (L.map (· % m)).Nodup) (hlen : L.length ≥ 2) :
    ∃ w ∈ L, w % m ≠ z % m := by
  cases L with
  | nil => simp at hlen
  | cons a L' =>
    cases L' with
    | nil => simp at hlen
    | cons b L'' =>
      rw [List.map_cons, List.map_cons, List.nodup_cons] at hnd
      have hab : a % m ≠ b % m := fun h => hnd.1 (h ▸ List.mem_cons_self _ _)
      by_cases ha : a % m = z % m
      · exact ⟨b, List.mem_cons_of_mem _ (List.mem_cons_self _ _), fun hb => hab (ha.trans hb.symm)⟩
      · exact ⟨a, List.mem_cons_self _ _, ha⟩

private theorem sum_tail_mod_of_sum_zero {z m : Nat} {Z' : List Nat}
    (hm : 0 < m) (hsum : (z + Z'.sum) % m = 0) :
    Z'.sum % m = (m - z % m) % m := by
  have hz_le : z % m ≤ m := Nat.le_of_lt (Nat.mod_lt z hm)
  have h1 : (z + Z'.sum + (m - z % m)) % m = (m - z % m) % m := by
    rw [Nat.add_mod (z + Z'.sum), hsum, Nat.zero_add, Nat.mod_mod]
  have hdm := Nat.div_add_mod z m
  have h2 : z + Z'.sum + (m - z % m) = Z'.sum + (z / m + 1) * m := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (z / m) m]
    omega
  rw [h2, Nat.add_mul_mod_self_right] at h1
  exact h1

/-! ### Theorem A: Upper Bound -/

private theorem extremal_upper_base_nodup {m : Nat} (hm3 : m ≥ 3)
    {A Z W : List Nat} (hperm : A.Perm (Z ++ W))
    (hZWnd : (Z ++ W).Nodup) (hZlen : Z.length = m) (hZsum : Z.sum % m = 0)
    (hWmod : (W.map (· % m)).Nodup)
    (hW_ge : (m ≤ 4 ∧ W.length ≥ m) ∨ (m ≥ 5 ∧ W.length ≥ m - 1)) :
    HasWeakSchurSol m (m + 1) A := by
  have hm0 : 0 < m := by omega
  have hWnd : W.Nodup := (nodup_append_iff.mp hZWnd).2.1
  have hZnd : Z.Nodup := (nodup_append_iff.mp hZWnd).1
  have hdisj : ∀ x ∈ Z, x ∉ W := nodup_append_disjoint hZWnd
  cases Z with
  | nil => simp at hZlen; omega
  | cons z Z' =>
    rw [List.nodup_cons] at hZnd
    have hZ'len : Z'.length = m - 1 := by simp at hZlen; omega
    have hZ'sum : Z'.sum % m = (m - z % m) % m :=
      sum_tail_mod_of_sum_zero hm0 (by simpa [List.sum_cons] using hZsum)
    have hW_ge2 : W.length ≥ 2 := by
      rcases hW_ge with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    rcases exists_mod_ne_of_nodup_two hWmod hW_ge2 with ⟨w₁, hw₁W, hw₁_ne⟩
    let W₁ := W.erase w₁
    have hW₁len : W₁.length = W.length - 1 := List.length_erase_of_mem hw₁W
    have hW₁mod : (W₁.map (· % m)).Nodup := nodup_map_erase (· % m) w₁ hWmod
    let f : Nat → Nat := fun w₂ => (w₁ + w₂ + (m - z % m)) % m
    have hpick : ∃ w₂ ∈ W₁, w₂ % m ≠ z % m ∧ f w₂ ∈ W.map (· % m) := by
      rcases hW_ge with ⟨hm4, hWm⟩ | ⟨hm5, hWm⟩
      · have hlen_map : (W.map (· % m)).length = m := by
          have hle := nodup_length_le_of_subset hWmod (fun r hr => by
            rcases List.mem_map.mp hr with ⟨w, _, rfl⟩
            rw [List.mem_range]; exact Nat.mod_lt w hm0)
          rw [List.length_map, List.length_range] at hle
          rw [List.length_map]; omega
        have hW_full : ∀ r < m, r ∈ W.map (· % m) :=
          mem_of_nodup_length_eq_bound hWmod
            (fun r hr => by rcases List.mem_map.mp hr with ⟨w, _, rfl⟩; exact Nat.mod_lt w hm0)
            hlen_map
        have hW₁_ge2 : W₁.length ≥ 2 := by omega
        rcases exists_mod_ne_of_nodup_two hW₁mod hW₁_ge2 with ⟨w₂, hw₂W₁, hw₂_ne⟩
        exact ⟨w₂, hw₂W₁, hw₂_ne, hW_full (f w₂) (Nat.mod_lt _ hm0)⟩
      · have hW₁_ge3 : W₁.length ≥ 3 := by omega
        have hUnd : (W₁.map f).Nodup := nodup_map_affine hm0 hW₁mod
        have htwo := two_in_of_nearly_full hWmod
          (fun r hr => by rcases List.mem_map.mp hr with ⟨w, _, rfl⟩; exact Nat.mod_lt w hm0)
          (by rw [List.length_map]; exact hWm)
          hUnd
          (fun u hu => by rcases List.mem_map.mp hu with ⟨w₂, _, rfl⟩; exact Nat.mod_lt _ hm0)
          (by rw [List.length_map]; exact hW₁_ge3)
        rcases htwo with ⟨u₁, u₂, hu_ne, hu₁U, hu₂U, hu₁R, hu₂R⟩
        by_cases hu1w1 : u₁ = w₁ % m
        · rcases List.mem_map.mp hu₂U with ⟨w₂, hw₂W₁, hfw₂⟩
          refine ⟨w₂, hw₂W₁, ?_, hfw₂.symm ▸ hu₂R⟩
          intro hmod_eq
          have hfw_eq : f w₂ = w₁ % m := affine_eq_of_mod_eq w₁ w₂ z m hm0 hmod_eq
          exact hu_ne (hu1w1.trans (hfw_eq.symm.trans hfw₂))
        · rcases List.mem_map.mp hu₁U with ⟨w₂, hw₂W₁, hfw₁⟩
          refine ⟨w₂, hw₂W₁, ?_, hfw₁.symm ▸ hu₁R⟩
          intro hmod_eq
          have hfw_eq : f w₂ = w₁ % m := affine_eq_of_mod_eq w₁ w₂ z m hm0 hmod_eq
          exact hu1w1 (hfw₁.symm.trans hfw_eq)
    rcases hpick with ⟨w₂, hw₂W₁, hw₂_ne, hfw₂R⟩
    have hw₂W : w₂ ∈ W := List.mem_of_mem_erase hw₂W₁
    have hw₂₁ : w₂ ≠ w₁ := mem_erase_ne_of_nodup hWnd hw₂W₁
    rcases List.mem_map.mp hfw₂R with ⟨y, hyW, hy_mod⟩
    have hyw₁ : y ≠ w₁ := by
      intro hy_eq
      have hy_mod' : (w₁ + w₂ + (m - z % m)) % m = w₁ % m :=
        hy_mod.symm.trans (congrArg (· % m) hy_eq)
      exact hw₂_ne (add_sub_mod_cancel_left w₁ w₂ z m hm0 hy_mod')
    have hyw₂ : y ≠ w₂ := by
      intro hy_eq
      have hy_mod' : (w₂ + w₁ + (m - z % m)) % m = w₂ % m := by
        have hcomm : w₂ + w₁ + (m - z % m) = w₁ + w₂ + (m - z % m) := by omega
        rw [hcomm]
        exact hy_mod.symm.trans (congrArg (· % m) hy_eq)
      exact hw₁_ne (add_sub_mod_cancel_left w₂ w₁ z m hm0 hy_mod')
    refine ⟨w₁ :: w₂ :: Z', y, ?_, ?_, ?_, ?_⟩
    · simp [hZ'len]; omega
    · rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, ?_, hZnd.2⟩
      · intro hm_mem
        rcases List.mem_cons.mp hm_mem with heq | hm1
        · exact hyw₁ heq
        · rcases List.mem_cons.mp hm1 with heq | hm2'
          · exact hyw₂ heq
          · exact hdisj y (List.mem_cons_of_mem z hm2') hyW
      · intro hm_mem
        rcases List.mem_cons.mp hm_mem with heq | hm2'
        · exact hw₂₁ heq.symm
        · exact hdisj w₁ (List.mem_cons_of_mem z hm2') hw₁W
      · exact fun hw₂Z' => hdisj w₂ (List.mem_cons_of_mem z hw₂Z') hw₂W
    · intro a ha
      rw [hperm.mem_iff, List.mem_append]
      rcases List.mem_cons.mp ha with rfl | ha1
      · exact Or.inr hyW
      · rcases List.mem_cons.mp ha1 with rfl | ha2
        · exact Or.inr hw₁W
        · rcases List.mem_cons.mp ha2 with rfl | haZ'
          · exact Or.inr hw₂W
          · exact Or.inl (List.mem_cons_of_mem z haZ')
    · rw [List.sum_cons, List.sum_cons, ← Nat.add_assoc]
      rw [Nat.add_mod (w₁ + w₂) Z'.sum m, hZ'sum]
      have hback : ((w₁ + w₂) % m + (m - z % m) % m) % m = f w₂ := by
        dsimp [f]
        exact (Nat.add_mod (w₁ + w₂) (m - z % m) m).symm
      exact hback.trans hy_mod.symm

theorem extremal_upper_base (m : Nat) (hm : m ≥ 2) (A : List Nat) (hnd : A.Nodup)
    (hlen : A.length ≥ extremalSize m (m + 1) + 1) :
    HasWeakSchurSol m (m + 1) A := by
  have hA_egz : A.length ≥ 2 * m - 1 := by
    dsimp [extremalSize, extremalExcess] at hlen
    split at hlen <;> try split at hlen
    all_goals omega
  rcases egz m (by omega) A hA_egz with ⟨Z, W, hperm, hZlen, hZsum⟩
  have hZWnd : (Z ++ W).Nodup := nodup_of_perm hperm hnd
  have hWnd : W.Nodup := (nodup_append_iff.mp hZWnd).2.1
  have hZnd : Z.Nodup := (nodup_append_iff.mp hZWnd).1
  have hdisj : ∀ x ∈ Z, x ∉ W := nodup_append_disjoint hZWnd
  have hWlen : W.length = A.length - m := by
    have := hperm.length_eq
    rw [List.length_append, hZlen] at this
    omega
  by_cases hWmod : (W.map (· % m)).Nodup
  · by_cases hm2 : m = 2
    · subst hm2
      have hW3 : W.length ≥ 3 := by
        dsimp [extremalSize, extremalExcess] at hlen
        omega
      have hsub : ∀ r ∈ W.map (· % 2), r ∈ List.range 2 := by
        intro r hr
        rcases List.mem_map.mp hr with ⟨w, _, rfl⟩
        rw [List.mem_range]
        exact Nat.mod_lt w (by omega)
      have hle := nodup_length_le_of_subset hWmod hsub
      rw [List.length_map, List.length_range] at hle
      omega
    · have hm3 : m ≥ 3 := by omega
      have hW_ge : (m ≤ 4 ∧ W.length ≥ m) ∨ (m ≥ 5 ∧ W.length ≥ m - 1) := by
        dsimp [extremalSize, extremalExcess] at hlen
        by_cases hm4 : m ≤ 4
        · left; refine ⟨hm4, ?_⟩
          split at hlen <;> try split at hlen
          all_goals omega
        · right; refine ⟨by omega, ?_⟩
          split at hlen <;> try split at hlen
          all_goals omega
      exact extremal_upper_base_nodup hm3 hperm hZWnd hZlen hZsum hWmod hW_ge
  · rcases exists_distinct_same_mod_of_not_nodup hWnd hWmod with
      ⟨w₁, w₂, hne12, hw₁W, hw₂W, hmod12⟩
    refine ⟨w₁ :: Z, w₂, by simp [hZlen], ?_, ?_, ?_⟩
    · rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, hZnd⟩
      · intro hmem
        rcases List.mem_cons.mp hmem with heq | hw₂Z
        · exact hne12 heq.symm
        · exact hdisj w₂ hw₂Z hw₂W
      · exact fun hw₁Z => hdisj w₁ hw₁Z hw₁W
    · intro a ha
      rw [hperm.mem_iff, List.mem_append]
      rcases List.mem_cons.mp ha with rfl | ha1
      · exact Or.inr hw₂W
      · rcases List.mem_cons.mp ha1 with rfl | haZ
        · exact Or.inr hw₁W
        · exact Or.inl haZ
    · rw [List.sum_cons, Nat.add_mod, hZsum, Nat.add_zero, Nat.mod_mod]
      exact hmod12

theorem extremal_upper (m q : Nat) (hm : m ≥ 2) (hq : q ≥ 1)
    (A : List Nat) (hnd : A.Nodup)
    (hlen : A.length ≥ extremalSize m (q * m + 1) + 1) :
    HasWeakSchurSol m (q * m + 1) A := by
  induction q generalizing A with
  | zero => omega
  | succ q' ih =>
    by_cases hq0 : q' = 0
    · subst hq0
      simpa using extremal_upper_base m hm A hnd (by simpa using hlen)
    · have hq'1 : q' ≥ 1 := by omega
      have hmul_step : (q' + 1) * m = q' * m + m := by rw [Nat.add_mul, Nat.one_mul]
      dsimp [extremalSize] at hlen
      rw [hmul_step] at hlen
      have hA_egz : A.length ≥ 2 * m - 1 := by
        have : q' * m ≥ 1 * m := Nat.mul_le_mul_right m hq'1
        omega
      rcases egz m (by omega) A hA_egz with ⟨Z₀, A', hperm, hZ₀len, hZ₀sum⟩
      have hZA'nd : (Z₀ ++ A').Nodup := nodup_of_perm hperm hnd
      have hA'nd : A'.Nodup := (nodup_append_iff.mp hZA'nd).2.1
      have hdisj : ∀ x ∈ Z₀, x ∉ A' := nodup_append_disjoint hZA'nd
      have hA'len : A'.length ≥ extremalSize m (q' * m + 1) + 1 := by
        have h1 := hperm.length_eq
        rw [List.length_append, hZ₀len] at h1
        dsimp [extremalSize]
        omega
      rcases ih hq'1 A' hA'nd hA'len with ⟨X', y, hX'len, hyX'nd, hyX'sub, hsum'⟩
      refine ⟨Z₀ ++ X', y, ?_, ?_, ?_, ?_⟩
      · rw [List.length_append, hZ₀len, hX'len, hmul_step]
        omega
      · rw [List.nodup_cons] at hyX'nd ⊢
        refine ⟨?_, ?_⟩
        · intro hy_mem
          rcases List.mem_append.mp hy_mem with hyZ₀ | hyX'
          · exact hdisj y hyZ₀ (hyX'sub y (List.mem_cons_self _ _))
          · exact hyX'nd.1 hyX'
        · rw [nodup_append_iff]
          refine ⟨(nodup_append_iff.mp hZA'nd).1, hyX'nd.2, ?_⟩
          intro x hxZ₀ hxX'
          exact hdisj x hxZ₀ (hyX'sub x (List.mem_cons_of_mem _ hxX'))
      · intro a ha
        rw [hperm.mem_iff, List.mem_append]
        rcases List.mem_cons.mp ha with rfl | ha_app
        · exact Or.inr (hyX'sub a (List.mem_cons_self _ _))
        · rcases List.mem_append.mp ha_app with haZ₀ | haX'
          · exact Or.inl haZ₀
          · exact Or.inr (hyX'sub a (List.mem_cons_of_mem _ haX'))
      · rw [sum_append_eq]
        have hsum_mod : (Z₀.sum + X'.sum) % m = X'.sum % m := by
          rw [Nat.add_mod, hZ₀sum, Nat.zero_add, Nat.mod_mod]
        exact hsum_mod.trans hsum'

/-! ### Reusable Lower-Bound Lemmas for Theorems A, B, and C -/

/-- `BoundedClassCount S P cap` asserts that every `Nodup` list of elements
    satisfying `S` and `P` has length at most `cap`. -/
def BoundedClassCount (S P : Nat → Prop) (cap : Nat) : Prop :=
  ∀ L : List Nat, L.Nodup → (∀ x ∈ L, S x ∧ P x) → L.length ≤ cap

theorem boundedClassCount_of_list {S P : Nat → Prop} (B : List Nat)
    (hcov : ∀ x, S x → x ∈ B) (p : Nat → Bool) (hp : ∀ x, P x → p x = true) :
    BoundedClassCount S P (B.countP p) := by
  intro L hLnd hL
  have hsub : ∀ x ∈ L, x ∈ B.filter p := by
    intro x hx
    rw [List.mem_filter]
    exact ⟨hcov x (hL x hx).1, hp x (hL x hx).2⟩
  have hle := nodup_length_le_of_subset hLnd hsub
  rwa [length_filter_eq_countP] at hle

private theorem twoClass_count_sum_mod (m s : Nat) (hm : m ≥ 2) (X : List Nat)
    (hX : ∀ x ∈ X, x % m = s % m ∨ x % m = (s + 1) % m) :
    ∃ a b : Nat,
      a = (X.filter (fun x => decide (x % m = s % m))).length ∧
      b = (X.filter (fun x => decide (x % m = (s + 1) % m))).length ∧
      a + b = X.length ∧
      X.sum % m = (X.length * s + b) % m := by
  have hneq : s % m ≠ (s + 1) % m := (mod_succ_ne_self s m hm).symm
  induction X with
  | nil => exact ⟨0, 0, rfl, rfl, rfl, by simp⟩
  | cons x xs ih =>
    rcases ih (fun z hz => hX z (List.mem_cons_of_mem x hz)) with ⟨a, b, ha, hb, hab, hsum⟩
    have hx := hX x (List.mem_cons_self _ _)
    rcases hx with hxs | hxs1
    · have hdec1 : decide (x % m = s % m) = true := decide_eq_true hxs
      have hdec2 : decide (x % m = (s + 1) % m) = false :=
        decide_eq_false (fun h => hneq (hxs.symm.trans h))
      refine ⟨a + 1, b, ?_, ?_, ?_, ?_⟩
      · simp [List.filter_cons, hdec1, ha]
      · simp [List.filter_cons, hdec2, hb]
      · simp [hab]; omega
      · rw [List.sum_cons, Nat.add_mod, hsum, hxs]
        have hL : (s % m + (xs.length * s + b) % m) % m = (s + (xs.length * s + b)) % m := by
          rw [Nat.add_mod s (xs.length * s + b) m]
        rw [hL, List.length_cons, Nat.add_mul, Nat.one_mul]
        congr 1; omega
    · have hdec1 : decide (x % m = s % m) = false :=
        decide_eq_false (fun h => hneq (h.symm.trans hxs1))
      have hdec2 : decide (x % m = (s + 1) % m) = true := decide_eq_true hxs1
      refine ⟨a, b + 1, ?_, ?_, ?_, ?_⟩
      · simp [List.filter_cons, hdec1, ha]
      · simp [List.filter_cons, hdec2, hb]
      · simp [hab]; omega
      · rw [List.sum_cons, Nat.add_mod, hsum, hxs1]
        have hL : ((s + 1) % m + (xs.length * s + b) % m) % m =
            ((s + 1) + (xs.length * s + b)) % m := by
          rw [Nat.add_mod (s + 1) (xs.length * s + b) m]
        rw [hL, List.length_cons, Nat.add_mul, Nat.one_mul]
        congr 1; omega

private theorem mod_eq_imp_sub_dvd {u v m : Nat} (hle : v ≤ u) (h : u % m = v % m) :
    m ∣ (u - v) := by
  by_cases hm0 : m = 0
  · subst hm0
    simp at h
    rw [h, Nat.sub_self]
    exact ⟨0, rfl⟩
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    have h1 : u = m * (u / m) + u % m := (Nat.div_add_mod u m).symm
    have h2 : v = m * (v / m) + v % m := (Nat.div_add_mod v m).symm
    have hdiv_le : v / m ≤ u / m := div_le_div_right_nat hle
    have hmul_le : m * (v / m) ≤ m * (u / m) := Nat.mul_le_mul_left m hdiv_le
    refine ⟨u / m - v / m, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega

/-- Unified two-residue lower bound (`q₀ + q₁ = q + 1`):
    Covers `m ≥ 5` general extremal (`q₀ = q, q₁ = 1`) AND `m = 2t ≥ 6` half-modulus (`q₀ = q₁ = r + 1`). -/
theorem twoClass_wsf_split {m q q₀ q₁ s : Nat} (hm : m ≥ 2) (_hq : q ≥ 1)
    (hq₀ : q₀ ≥ 1) (hq₁ : q₁ ≥ 1) (hsumq : q₀ + q₁ = q + 1)
    {S : Nat → Prop}
    (hres : ∀ x, S x → x % m = s % m ∨ x % m = (s + 1) % m)
    (hcap0 : BoundedClassCount S (fun x => x % m = s % m) (q₀ * m - 1))
    (hcap1 : BoundedClassCount S (fun x => x % m = (s + 1) % m) (q₁ * m - 1)) :
    ¬ HasWeakSchurSolPred m (q * m + 1) S := by
  intro ⟨X, y, hXlen, hyXnd, hyXsub, hXsum⟩
  rw [List.nodup_cons] at hyXnd
  have hXnd : X.Nodup := hyXnd.2
  have hXres : ∀ x ∈ X, x % m = s % m ∨ x % m = (s + 1) % m :=
    fun x hx => hres x (hyXsub x (List.mem_cons_of_mem _ hx))
  rcases twoClass_count_sum_mod m s hm X hXres with ⟨a, b, ha, hb, hab, hsum_mod⟩
  let Xa := X.filter (fun x => decide (x % m = s % m))
  let Xb := X.filter (fun x => decide (x % m = (s + 1) % m))
  have ha_le : a ≤ q₀ * m - 1 := by
    rw [ha]
    apply hcap0 Xa (hXnd.filter _)
    intro x hx
    rw [List.mem_filter] at hx
    exact ⟨hyXsub x (List.mem_cons_of_mem _ hx.1), decide_eq_true_iff.mp hx.2⟩
  have hb_le : b ≤ q₁ * m - 1 := by
    rw [hb]
    apply hcap1 Xb (hXnd.filter _)
    intro x hx
    rw [List.mem_filter] at hx
    exact ⟨hyXsub x (List.mem_cons_of_mem _ hx.1), decide_eq_true_iff.mp hx.2⟩
  have hXsum_simp : X.sum % m = (s + b) % m := by
    rw [hsum_mod, hXlen]
    have hexp : (q * m + 1) * s + b = (s + b) + (q * s) * m := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_right_comm q m s]
      omega
    rw [hexp, Nat.add_mul_mod_self_right]
  have hy_res := hres y (hyXsub y (List.mem_cons_self _ _))
  rcases hy_res with hys | hys1
  · have hmod_b : (s + b) % m = (s + 0) % m := by
      rw [Nat.add_zero]
      exact hXsum_simp.symm.trans (hXsum.trans hys)
    have hb_mod0 : b % m = 0 := by
      have := mod_cancel_left s b 0 m (by omega) hmod_b
      simpa using this
    have hdvd_b : m ∣ b := Nat.dvd_of_mod_eq_zero hb_mod0
    rcases hdvd_b with ⟨t, ht⟩
    have ha_y : a + 1 ≤ q₀ * m - 1 := by
      have hlen_y : (y :: Xa).length ≤ q₀ * m - 1 := by
        apply hcap0 (y :: Xa)
        · rw [List.nodup_cons]
          exact ⟨fun h => hyXnd.1 (List.mem_filter.mp h).1, hXnd.filter _⟩
        · intro x hx
          rcases List.mem_cons.mp hx with heq | hxXa
          · rw [heq]; exact ⟨hyXsub y (List.mem_cons_self _ _), hys⟩
          · rw [List.mem_filter] at hxXa
            exact ⟨hyXsub x (List.mem_cons_of_mem _ hxXa.1), decide_eq_true_iff.mp hxXa.2⟩
      rw [List.length_cons, ← ha] at hlen_y
      exact hlen_y
    have hq₀m : q₀ * m ≥ 2 := by
      have := Nat.mul_le_mul hq₀ hm; omega
    have hq₁m : q₁ * m ≥ 2 := by
      have := Nat.mul_le_mul hq₁ hm; omega
    have ht_le : t ≤ q₁ - 1 := by
      rcases (by omega : t ≤ q₁ - 1 ∨ t ≥ q₁) with h | h
      · exact h
      · have hmul_le : m * q₁ ≤ m * t := Nat.mul_le_mul_left m h
        rw [Nat.mul_comm m q₁] at hmul_le
        omega
    have hb_max : b ≤ (q₁ - 1) * m := by
      rw [ht, Nat.mul_comm]
      exact Nat.mul_le_mul_right m ht_le
    have hq_eq : q * m + 1 = q₀ * m + (q₁ - 1) * m + 1 := by
      have hq' : q = q₀ + (q₁ - 1) := by omega
      rw [hq', Nat.add_mul]
    omega
  · have hmod_b : (s + b) % m = (s + 1) % m :=
      hXsum_simp.symm.trans (hXsum.trans hys1)
    have hb_ge1 : b ≥ 1 := by
      rcases Nat.eq_zero_or_pos b with rfl | hbpos
      · rw [Nat.add_zero] at hmod_b
        exact absurd hmod_b.symm (mod_succ_ne_self s m hm)
      · exact hbpos
    have hdvd_b1 : m ∣ (b - 1) := by
      have hsub : (s + b) - (s + 1) = b - 1 := by omega
      rw [← hsub]
      exact mod_eq_imp_sub_dvd (by omega) hmod_b
    rcases hdvd_b1 with ⟨t, ht⟩
    have hb_y : b + 1 ≤ q₁ * m - 1 := by
      have hlen_y : (y :: Xb).length ≤ q₁ * m - 1 := by
        apply hcap1 (y :: Xb)
        · rw [List.nodup_cons]
          exact ⟨fun h => hyXnd.1 (List.mem_filter.mp h).1, hXnd.filter _⟩
        · intro x hx
          rcases List.mem_cons.mp hx with heq | hxXb
          · rw [heq]; exact ⟨hyXsub y (List.mem_cons_self _ _), hys1⟩
          · rw [List.mem_filter] at hxXb
            exact ⟨hyXsub x (List.mem_cons_of_mem _ hxXb.1), decide_eq_true_iff.mp hxXb.2⟩
      rw [List.length_cons, ← hb] at hlen_y
      exact hlen_y
    have hq₀m : q₀ * m ≥ 2 := by
      have := Nat.mul_le_mul hq₀ hm; omega
    have hq₁m : q₁ * m ≥ 2 := by
      have := Nat.mul_le_mul hq₁ hm; omega
    have ht_le : t ≤ q₁ - 1 := by
      rcases (by omega : t ≤ q₁ - 1 ∨ t ≥ q₁) with h | h
      · exact h
      · have hmul_le : m * q₁ ≤ m * t := Nat.mul_le_mul_left m h
        rw [Nat.mul_comm m q₁] at hmul_le
        omega
    have hb_max : b ≤ (q₁ - 1) * m + 1 := by
      have : m * t ≤ m * (q₁ - 1) := Nat.mul_le_mul_left m ht_le
      rw [Nat.mul_comm (q₁ - 1) m]
      omega
    have hq_eq : q * m + 1 = q₀ * m + (q₁ - 1) * m + 1 := by
      have hq' : q = q₀ + (q₁ - 1) := by omega
      rw [hq', Nat.add_mul]
    omega

/-- Small-modulus (`m ∈ {2, 3}`) two-residue lower bound:
    at most `q * m + 1` elements `≡ s` and at most `1` element `≡ s + 1`. -/
theorem twoClass_wsf_capOne {m q s : Nat} (hm : m ≥ 2) (_hq : q ≥ 1)
    {S : Nat → Prop}
    (hres : ∀ x, S x → x % m = s % m ∨ x % m = (s + 1) % m)
    (hcap0 : BoundedClassCount S (fun x => x % m = s % m) (q * m + 1))
    (hcap1 : BoundedClassCount S (fun x => x % m = (s + 1) % m) 1) :
    ¬ HasWeakSchurSolPred m (q * m + 1) S := by
  intro ⟨X, y, hXlen, hyXnd, hyXsub, hXsum⟩
  rw [List.nodup_cons] at hyXnd
  have hXnd : X.Nodup := hyXnd.2
  have hXres : ∀ x ∈ X, x % m = s % m ∨ x % m = (s + 1) % m :=
    fun x hx => hres x (hyXsub x (List.mem_cons_of_mem _ hx))
  rcases twoClass_count_sum_mod m s hm X hXres with ⟨a, b, ha, hb, hab, hsum_mod⟩
  let Xa := X.filter (fun x => decide (x % m = s % m))
  let Xb := X.filter (fun x => decide (x % m = (s + 1) % m))
  have hb_le : b ≤ 1 := by
    rw [hb]
    apply hcap1 Xb (hXnd.filter _)
    intro x hx
    rw [List.mem_filter] at hx
    exact ⟨hyXsub x (List.mem_cons_of_mem _ hx.1), decide_eq_true_iff.mp hx.2⟩
  have hXsum_simp : X.sum % m = (s + b) % m := by
    rw [hsum_mod, hXlen]
    have hexp : (q * m + 1) * s + b = (s + b) + (q * s) * m := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_right_comm q m s]
      omega
    rw [hexp, Nat.add_mul_mod_self_right]
  have hy_res := hres y (hyXsub y (List.mem_cons_self _ _))
  rcases hy_res with hys | hys1
  · have hmod_b : (s + b) % m = s % m := hXsum_simp.symm.trans (hXsum.trans hys)
    have hb0 : b = 0 := by
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      · rfl
      · exact absurd hmod_b (mod_succ_ne_self s m hm)
    have ha_y : a + 1 ≤ q * m + 1 := by
      have hlen_y : (y :: Xa).length ≤ q * m + 1 := by
        apply hcap0 (y :: Xa)
        · rw [List.nodup_cons]
          exact ⟨fun h => hyXnd.1 (List.mem_filter.mp h).1, hXnd.filter _⟩
        · intro x hx
          rcases List.mem_cons.mp hx with heq | hxXa
          · rw [heq]; exact ⟨hyXsub y (List.mem_cons_self _ _), hys⟩
          · rw [List.mem_filter] at hxXa
            exact ⟨hyXsub x (List.mem_cons_of_mem _ hxXa.1), decide_eq_true_iff.mp hxXa.2⟩
      rw [List.length_cons, ← ha] at hlen_y
      exact hlen_y
    omega
  · have hb_y : b + 1 ≤ 1 := by
      have hlen_y : (y :: Xb).length ≤ 1 := by
        apply hcap1 (y :: Xb)
        · rw [List.nodup_cons]
          exact ⟨fun h => hyXnd.1 (List.mem_filter.mp h).1, hXnd.filter _⟩
        · intro x hx
          rcases List.mem_cons.mp hx with heq | hxXb
          · rw [heq]; exact ⟨hyXsub y (List.mem_cons_self _ _), hys1⟩
          · rw [List.mem_filter] at hxXb
            exact ⟨hyXsub x (List.mem_cons_of_mem _ hxXb.1), decide_eq_true_iff.mp hxXb.2⟩
      rw [List.length_cons, ← hb] at hlen_y
      exact hlen_y
    have hb0 : b = 0 := by omega
    rw [hb0, Nat.add_zero] at hXsum_simp
    have hmod_1 : s % m = (s + 1) % m := hXsum_simp.symm.trans (hXsum.trans hys1)
    exact absurd hmod_1.symm (mod_succ_ne_self s m hm)

/-! ### Duality and Lower-Bound Lemmas for `m = 4` -/

private theorem perm_of_nodup_subset_diff1 {A B : List Nat}
    (hAnd : A.Nodup) (hBnd : B.Nodup)
    (hsub : ∀ x ∈ A, x ∈ B) (hlen : A.length + 1 = B.length) :
    ∃ z ∈ B, z ∉ A ∧ B.Perm (z :: A) := by
  have hex : ∃ z ∈ B, z ∉ A := by
    exact Classical.byContradiction fun hno => by
      have hBsub : ∀ x ∈ B, x ∈ A := fun x hx =>
        Classical.byContradiction fun hxA => hno ⟨x, hx, hxA⟩
      have hle := nodup_length_le_of_subset hBnd hBsub
      omega
  rcases hex with ⟨z, hzB, hzA⟩
  refine ⟨z, hzB, hzA, ?_⟩
  have hnd_zA : (z :: A).Nodup := List.nodup_cons.mpr ⟨hzA, hAnd⟩
  have hsub1 : ∀ x ∈ B, x ∈ z :: A := by
    intro x hxB
    by_cases hxz : x = z
    · exact hxz ▸ List.mem_cons_self _ _
    · exact Classical.byContradiction fun hx_not => by
        have hnd2 : (x :: z :: A).Nodup := List.nodup_cons.mpr ⟨hx_not, hnd_zA⟩
        have hsub2 : ∀ u ∈ x :: z :: A, u ∈ B := by
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu1
          · exact hxB
          · rcases List.mem_cons.mp hu1 with rfl | huA
            · exact hzB
            · exact hsub u huA
        have hle := nodup_length_le_of_subset hnd2 hsub2
        rw [List.length_cons, List.length_cons] at hle
        omega
  exact perm_of_nodup_mutual hBnd hnd_zA hsub1 (fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hxA
    · exact hzB
    · exact hsub x hxA)

theorem mod4_sol_iff_dual {q : Nat} {B : List Nat} (hBnd : B.Nodup)
    (hBlen : B.length = 4 * q + 3) :
    HasWeakSchurSol 4 (4 * q + 1) B ↔
      ∃ y z : Nat, y ∈ B ∧ z ∈ B ∧ y ≠ z ∧ (2 * y + z) % 4 = B.sum % 4 := by
  constructor
  · intro ⟨X, y, hXlen, hyXnd, hyXsub, hXsum⟩
    have hlen1 : (y :: X).length + 1 = B.length := by
      rw [List.length_cons, hXlen, hBlen]
    rcases perm_of_nodup_subset_diff1 hyXnd hBnd hyXsub hlen1 with ⟨z, hzB, hzyX, hperm⟩
    have hzy : y ≠ z := fun h => hzyX (h ▸ List.mem_cons_self _ _)
    refine ⟨y, z, hyXsub y (List.mem_cons_self _ _), hzB, hzy, ?_⟩
    have hsum_eq : B.sum = z + y + X.sum := by
      have := perm_sum_eq hperm
      simp only [List.sum_cons] at this
      omega
    rw [hsum_eq, Nat.add_mod (z + y) X.sum 4, hXsum, ← Nat.add_mod]
    congr 1
    omega
  · intro ⟨y, z, hyB, hzB, hyz, hmod⟩
    let B₁ := B.erase y
    let X := B₁.erase z
    have hB₁nd : B₁.Nodup := hBnd.erase y
    have hB₁len : B₁.length = 4 * q + 2 := by
      rw [List.length_erase_of_mem hyB, hBlen]
      omega
    have hzB₁ : z ∈ B₁ := (List.mem_erase_of_ne hyz.symm).mpr hzB
    have hXlen : X.length = 4 * q + 1 := by
      rw [List.length_erase_of_mem hzB₁, hB₁len]
      omega
    have hXnd : X.Nodup := hB₁nd.erase z
    have hyX : y ∉ X := by
      intro hy_mem
      have hyB₁ : y ∈ B₁ := List.mem_of_mem_erase hy_mem
      exact mem_erase_ne_of_nodup hBnd hyB₁ rfl
    have hperm : B.Perm (y :: z :: X) := by
      have h1 : B.Perm (y :: B₁) := List.perm_cons_erase hyB
      have h2 : B₁.Perm (z :: X) := List.perm_cons_erase hzB₁
      exact h1.trans (List.Perm.cons y h2)
    have hsum_eq : B.sum = y + z + X.sum := by
      have := perm_sum_eq hperm
      simp only [List.sum_cons] at this
      omega
    refine ⟨X, y, hXlen, List.nodup_cons.mpr ⟨hyX, hXnd⟩, ?_, ?_⟩
    · intro a ha
      exact hperm.mem_iff.mpr (by
        rcases List.mem_cons.mp ha with rfl | haX
        · exact List.mem_cons_self _ _
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ haX))
    · have h1 : (y + z + X.sum) % 4 = (2 * y + z) % 4 := by
        rw [← hsum_eq, hmod]
      have h2 : ((y + z) + X.sum) % 4 = ((y + z) + y) % 4 := by
        have hL : (y + z) + X.sum = y + z + X.sum := by omega
        have hR : (y + z) + y = 2 * y + z := by omega
        rw [hL, hR]
        exact h1
      exact mod_cancel_left (y + z) X.sum y 4 (by omega) h2

theorem mod4_balanced_wsf {q : Nat} {B : List Nat} (hBnd : B.Nodup)
    (hBlen : B.length = 4 * q + 2) (hBodd : B.sum % 2 = 1) :
    IsWeaklySumFree 4 (4 * q + 1) B := by
  intro ⟨X, y, hXlen, hyXnd, hyXsub, hXsum⟩
  have hlen_eq : (y :: X).length = B.length := by rw [List.length_cons, hXlen, hBlen]
  have hsubB : ∀ x ∈ B, x ∈ y :: X := by
    intro x hxB
    exact Classical.byContradiction fun hx_not => by
      have hnd2 : (x :: y :: X).Nodup := List.nodup_cons.mpr ⟨hx_not, hyXnd⟩
      have hsub2 : ∀ u ∈ x :: y :: X, u ∈ B := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hxB
        · exact hyXsub u hu'
      have hle := nodup_length_le_of_subset hnd2 hsub2
      rw [List.length_cons] at hle
      omega
  have hperm : B.Perm (y :: X) := perm_of_nodup_mutual hBnd hyXnd hsubB hyXsub
  have hsum_eq : B.sum = y + X.sum := by
    have := perm_sum_eq hperm
    simpa [List.sum_cons] using this
  have hmod2 : X.sum % 2 = y % 2 := by
    have h1 := congrArg (· % 2) hXsum
    have h2 : (X.sum % 4) % 2 = X.sum % 2 := Nat.mod_mod_of_dvd X.sum (⟨2, rfl⟩ : 2 ∣ 4)
    have h3 : (y % 4) % 2 = y % 2 := Nat.mod_mod_of_dvd y (⟨2, rfl⟩ : 2 ∣ 4)
    omega
  omega

private theorem mod4_lin_congr {a b y z : Nat} (hy : y % 4 = a % 4) (hz : z % 4 = b % 4) :
    (2 * y + z) % 4 = (2 * a + b) % 4 := by
  rw [Nat.add_mod (2 * y) z 4, Nat.mul_mod 2 y 4, hy, hz,
      ← Nat.mul_mod 2 a 4, ← Nat.add_mod (2 * a) b 4]

theorem mod4_extremal_wsf {q s : Nat} {B : List Nat} (hBnd : B.Nodup)
    (hBlen : B.length = 4 * q + 3)
    (hBres : ∀ x ∈ B, x % 4 = s % 4 ∨ x % 4 = (s + 1) % 4 ∨ x % 4 = (s + 2) % 4)
    (hc1 : B.countP (fun x => decide (x % 4 = (s + 1) % 4)) = 1)
    (hsum4 : B.sum % 4 = (3 * s + 3) % 4) :
    IsWeaklySumFree 4 (4 * q + 1) B := by
  intro hsol
  rcases (mod4_sol_iff_dual hBnd hBlen).mp hsol with ⟨y, z, hyB, hzB, hyz, hmod⟩
  rw [hsum4] at hmod
  have hnot_both_s1 : ¬ (y % 4 = (s + 1) % 4 ∧ z % 4 = (s + 1) % 4) := by
    intro ⟨hy1, hz1⟩
    have hle : ([y, z]).length ≤ (B.filter (fun x => decide (x % 4 = (s + 1) % 4))).length := by
      apply nodup_length_le_of_subset
      · rw [List.nodup_cons, List.nodup_cons]
        exact ⟨fun h => hyz (by simpa using h), by simp⟩
      · intro u hu
        rw [List.mem_filter]
        rcases List.mem_cons.mp hu with rfl | hu1
        · exact ⟨hyB, decide_eq_true hy1⟩
        · rcases List.mem_cons.mp hu1 with rfl | hu2
          · exact ⟨hzB, decide_eq_true hz1⟩
          · simp at hu2
    rw [length_filter_eq_countP, hc1] at hle
    simp at hle
  have hy_cases := hBres y hyB
  have hz_cases := hBres z hzB
  have hbad : (2 * y + z) % 4 ≠ (3 * s + 3) % 4 := by
    rcases hy_cases with hy0 | hy1 | hy2 <;> rcases hz_cases with hz0 | hz1 | hz2
    · rw [mod4_lin_congr hy0 hz0]; omega
    · rw [mod4_lin_congr hy0 hz1]; omega
    · rw [mod4_lin_congr hy0 hz2]; omega
    · rw [mod4_lin_congr hy1 hz0]; omega
    · exact absurd ⟨hy1, hz1⟩ hnot_both_s1
    · rw [mod4_lin_congr hy1 hz2]
      have : 2 * (s + 1) + (s + 2) = 3 * s + 4 := by omega
      rw [this, Nat.add_mod_right]; omega
    · rw [mod4_lin_congr hy2 hz0]
      have : 2 * (s + 2) + s = 3 * s + 4 := by omega
      rw [this, Nat.add_mod_right]; omega
    · rw [mod4_lin_congr hy2 hz1]
      have : 2 * (s + 2) + (s + 1) = (3 * s + 1) + 4 := by omega
      rw [this, Nat.add_mod_right]; omega
    · rw [mod4_lin_congr hy2 hz2]
      have : 2 * (s + 2) + (s + 2) = (3 * s + 2) + 4 := by omega
      rw [this, Nat.add_mod_right]; omega
  exact hbad hmod

/-! ### Explicit Construction for Theorem A Lower Bound -/

private def residueProg (m r c : Nat) : List Nat :=
  (List.range c).map (fun j => j * m + r)

private theorem residueProg_length (m r c : Nat) : (residueProg m r c).length = c := by
  simp [residueProg]

private theorem residueProg_nodup {m : Nat} (hm : m ≥ 1) (r c : Nat) :
    (residueProg m r c).Nodup := by
  dsimp [residueProg]
  induction c with
  | zero => simp
  | succ c ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, nodup_append_iff]
    refine ⟨ih, by simp, ?_⟩
    intro x hx hy
    rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    simp only [List.mem_singleton] at hy
    have : j * m < c * m := Nat.mul_lt_mul_of_pos_right hj (by omega)
    omega

private theorem residueProg_mem_mod {m : Nat} (r c x : Nat)
    (hx : x ∈ residueProg m r c) : x % m = r % m := by
  rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
  rw [Nat.add_comm, Nat.add_mul_mod_self_right]

private theorem residueProg_disjoint {m : Nat} {r₁ r₂ c₁ c₂ : Nat}
    (hne : r₁ % m ≠ r₂ % m) :
    ∀ x ∈ residueProg m r₁ c₁, x ∉ residueProg m r₂ c₂ := by
  intro x hx1 hx2
  exact hne ((residueProg_mem_mod r₁ c₁ x hx1).symm.trans (residueProg_mem_mod r₂ c₂ x hx2))

private theorem residueProg_sum {m r c : Nat} :
    (residueProg m r c).sum % m = (c * r) % m := by
  dsimp [residueProg]
  induction c with
  | zero => simp
  | succ c ih =>
    rw [List.range_succ, List.map_append, List.map_singleton]
    rw [sum_append_eq]
    have hsing : [c * m + r].sum = c * m + r := by simp
    rw [hsing, Nat.add_mod, ih, Nat.add_mul, Nat.one_mul]
    rw [Nat.add_comm (c * m) r, Nat.add_mul_mod_self_right, ← Nat.add_mod]

/-- Theorem A (Lower Bound): for all `m ≥ 2` and `q ≥ 1`, there exists a `Nodup` list
    of exact length `extremalSize m (q * m + 1)` that is weakly `(q * m + 1)`-sum-free mod `m`. -/
theorem extremal_lower (m q : Nat) (hm : m ≥ 2) (hq : q ≥ 1) :
    ∃ A : List Nat, A.Nodup ∧ A.length = extremalSize m (q * m + 1) ∧
      IsWeaklySumFree m (q * m + 1) A := by
  by_cases hm3 : m ≤ 3
  · let A := residueProg m 0 (q * m + 1) ++ residueProg m 1 1
    have h01 : (0 : Nat) % m ≠ 1 % m := by
      rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)]; omega
    have hAnd : A.Nodup := by
      rw [nodup_append_iff]
      exact ⟨residueProg_nodup (by omega) 0 _, residueProg_nodup (by omega) 1 _,
        residueProg_disjoint h01⟩
    have hAlen : A.length = extremalSize m (q * m + 1) := by
      rw [List.length_append, residueProg_length, residueProg_length]
      dsimp [extremalSize, extremalExcess]
      simp [hm3]
    refine ⟨A, hAnd, hAlen, ?_⟩
    have hres : ∀ x, x ∈ A → x % m = 0 % m ∨ x % m = (0 + 1) % m := by
      intro x hx
      rcases List.mem_append.mp hx with hx0 | hx1
      · exact Or.inl (residueProg_mem_mod 0 _ x hx0)
      · exact Or.inr (residueProg_mem_mod 1 _ x hx1)
    have hcap0 : BoundedClassCount (· ∈ A) (fun x => x % m = 0 % m) (q * m + 1) := by
      intro L hLnd hL
      have hsub : ∀ x ∈ L, x ∈ residueProg m 0 (q * m + 1) := by
        intro x hx
        rcases List.mem_append.mp (hL x hx).1 with hx0 | hx1
        · exact hx0
        · exact absurd ((hL x hx).2.symm.trans (residueProg_mem_mod 1 _ x hx1)) h01
      exact Nat.le_trans (nodup_length_le_of_subset hLnd hsub) (Nat.le_of_eq (residueProg_length m 0 _))
    have hcap1 : BoundedClassCount (· ∈ A) (fun x => x % m = (0 + 1) % m) 1 := by
      intro L hLnd hL
      have hsub : ∀ x ∈ L, x ∈ residueProg m 1 1 := by
        intro x hx
        rcases List.mem_append.mp (hL x hx).1 with hx0 | hx1
        · exact absurd ((residueProg_mem_mod 0 _ x hx0).symm.trans (hL x hx).2) h01
        · exact hx1
      exact Nat.le_trans (nodup_length_le_of_subset hLnd hsub) (Nat.le_of_eq (residueProg_length m 1 1))
    exact twoClass_wsf_capOne hm hq hres hcap0 hcap1
  · by_cases hm4 : m = 4
    · subst hm4
      let A := residueProg 4 0 (2 * q + 1) ++ residueProg 4 1 1 ++ residueProg 4 2 (2 * q + 1)
      have h01 : (0 : Nat) % 4 ≠ 1 % 4 := by omega
      have h02 : (0 : Nat) % 4 ≠ 2 % 4 := by omega
      have h12 : (1 : Nat) % 4 ≠ 2 % 4 := by omega
      have hAnd : A.Nodup := by
        rw [nodup_append_iff, nodup_append_iff]
        refine ⟨⟨residueProg_nodup (by omega) 0 _, residueProg_nodup (by omega) 1 _,
          residueProg_disjoint h01⟩, residueProg_nodup (by omega) 2 _, ?_⟩
        intro x hx hy
        rcases List.mem_append.mp hx with hx0 | hx1
        · exact residueProg_disjoint h02 x hx0 hy
        · exact residueProg_disjoint h12 x hx1 hy
      have hAlen : A.length = extremalSize 4 (q * 4 + 1) := by
        rw [List.length_append, List.length_append,
            residueProg_length, residueProg_length, residueProg_length]
        dsimp [extremalSize, extremalExcess]
        omega
      refine ⟨A, hAnd, hAlen, ?_⟩
      have hAlen' : A.length = 4 * q + 3 := by
        rw [hAlen]; dsimp [extremalSize, extremalExcess]; omega
      have hAres : ∀ x ∈ A, x % 4 = 0 % 4 ∨ x % 4 = (0 + 1) % 4 ∨ x % 4 = (0 + 2) % 4 := by
        intro x hx
        rcases List.mem_append.mp hx with hx01 | hx2
        · rcases List.mem_append.mp hx01 with hx0 | hx1
          · exact Or.inl (residueProg_mem_mod 0 _ x hx0)
          · exact Or.inr (Or.inl (residueProg_mem_mod 1 _ x hx1))
        · exact Or.inr (Or.inr (residueProg_mem_mod 2 _ x hx2))
      have hc1 : A.countP (fun x => decide (x % 4 = (0 + 1) % 4)) = 1 := by
        rw [countP_append_eq, countP_append_eq]
        have hc0 : (residueProg 4 0 (2 * q + 1)).countP (fun x => decide (x % 4 = 1)) = 0 := by
          rw [← length_filter_eq_countP]
          have : (residueProg 4 0 (2 * q + 1)).filter (fun x => decide (x % 4 = 1)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx hdec
            exact h01 ((residueProg_mem_mod 0 _ x hx).symm.trans (decide_eq_true_iff.mp hdec))
          simp [this]
        have hc2 : (residueProg 4 2 (2 * q + 1)).countP (fun x => decide (x % 4 = 1)) = 0 := by
          rw [← length_filter_eq_countP]
          have : (residueProg 4 2 (2 * q + 1)).filter (fun x => decide (x % 4 = 1)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx hdec
            exact h12.symm ((residueProg_mem_mod 2 _ x hx).symm.trans (decide_eq_true_iff.mp hdec))
          simp [this]
        have hc1' : (residueProg 4 1 1).countP (fun x => decide (x % 4 = 1)) = 1 := by
          rfl
        simp only [Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < 4)]
        rw [hc0, hc1', hc2]
      have hsum4 : A.sum % 4 = (3 * 0 + 3) % 4 := by
        rw [sum_append_eq, sum_append_eq]
        rw [Nat.add_mod, Nat.add_mod (residueProg 4 0 (2 * q + 1)).sum,
            residueProg_sum, residueProg_sum, residueProg_sum]
        have h4 : (2 * q + 1) * 0 = 0 := Nat.mul_zero _
        have h5 : 1 * 1 = 1 := rfl
        have h6 : (2 * q + 1) * 2 = 4 * q + 2 := by omega
        rw [h4, h5, h6, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
        have hstep1 : (1 % 4 + (4 * q + 2) % 4) % 4 = (1 + (4 * q + 2)) % 4 :=
          (Nat.add_mod 1 (4 * q + 2) 4).symm
        rw [hstep1]
        have h12 : 1 + (4 * q + 2) = 3 + q * 4 := by omega
        rw [h12, Nat.add_mul_mod_self_right]
      have hwsf := mod4_extremal_wsf hAnd hAlen' hAres hc1 hsum4
      simpa [Nat.mul_comm 4 q] using hwsf
    · have hm5 : m ≥ 5 := by omega
      let A := residueProg m 0 (q * m - 1) ++ residueProg m 1 (m - 1)
      have h01 : (0 : Nat) % m ≠ 1 % m := by
        rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)]; omega
      have hAnd : A.Nodup := by
        rw [nodup_append_iff]
        exact ⟨residueProg_nodup (by omega) 0 _, residueProg_nodup (by omega) 1 _,
          residueProg_disjoint h01⟩
      have hAlen : A.length = extremalSize m (q * m + 1) := by
        rw [List.length_append, residueProg_length, residueProg_length]
        dsimp [extremalSize, extremalExcess]
        have hnot3 : ¬ m ≤ 3 := hm3
        have hnot4 : m ≠ 4 := hm4
        simp only [hnot3, ↓reduceIte, hnot4]
        have hqm : q * m ≥ 5 := by
          have : 1 * 5 ≤ q * m := Nat.mul_le_mul hq hm5
          omega
        omega
      refine ⟨A, hAnd, hAlen, ?_⟩
      have hres : ∀ x, x ∈ A → x % m = 0 % m ∨ x % m = (0 + 1) % m := by
        intro x hx
        rcases List.mem_append.mp hx with hx0 | hx1
        · exact Or.inl (residueProg_mem_mod 0 _ x hx0)
        · exact Or.inr (residueProg_mem_mod 1 _ x hx1)
      have hcap0 : BoundedClassCount (· ∈ A) (fun x => x % m = 0 % m) (q * m - 1) := by
        intro L hLnd hL
        have hsub : ∀ x ∈ L, x ∈ residueProg m 0 (q * m - 1) := by
          intro x hx
          rcases List.mem_append.mp (hL x hx).1 with hx0 | hx1
          · exact hx0
          · exact absurd ((hL x hx).2.symm.trans (residueProg_mem_mod 1 _ x hx1)) h01
        exact Nat.le_trans (nodup_length_le_of_subset hLnd hsub) (Nat.le_of_eq (residueProg_length m 0 _))
      have hcap1 : BoundedClassCount (· ∈ A) (fun x => x % m = (0 + 1) % m) (1 * m - 1) := by
        intro L hLnd hL
        have hsub : ∀ x ∈ L, x ∈ residueProg m 1 (m - 1) := by
          intro x hx
          rcases List.mem_append.mp (hL x hx).1 with hx0 | hx1
          · exact absurd ((residueProg_mem_mod 0 _ x hx0).symm.trans (hL x hx).2) h01
          · exact hx1
        have hle := Nat.le_trans (nodup_length_le_of_subset hLnd hsub)
          (Nat.le_of_eq (residueProg_length m 1 (m - 1)))
        simpa using hle
      exact twoClass_wsf_split hm hq hq (by omega) (by omega) hres hcap0 hcap1

end ModularWeakSchur
