import ModularWeakSchur.MultiColor

namespace ModularWeakSchur

/-! Maximum residue profiles modulo five and the small-color upper obstruction. -/

def modFiveCount (A : List Nat) (r : Nat) : Nat :=
  A.countP fun x => decide (x % 5 = r)

theorem modFive_count_sum_eq_length (A : List Nat) :
    modFiveCount A 0 + modFiveCount A 1 + modFiveCount A 2 +
      modFiveCount A 3 + modFiveCount A 4 = A.length := by
  induction A with
  | nil => rfl
  | cons x xs ih =>
    have h : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
    rcases h with h | h | h | h | h <;>
      simp only [modFiveCount, List.countP_cons, List.length_cons, h] at * <;>
      simp_all <;> omega

theorem modFive_class_len_le {q : Nat} {A : List Nat} (hq : q ≥ 1)
    (hnd : A.Nodup) (hwsf : IsWeaklySumFree 5 (5*q+1) A) :
    A.length ≤ 5*q+3 := by
  apply Classical.byContradiction
  intro h
  have hlen : A.length ≥ extremalSize 5 (q*5+1) + 1 := by
    simp [extremalSize, extremalExcess]
    omega
  apply hwsf
  rw [Nat.mul_comm]
  exact extremal_upper 5 q (by decide) hq A hnd hlen

private theorem modFive_forbid_pair {q : Nat} {A : List Nat} (hnd : A.Nodup)
    (hlen : A.length = 5*q+3) (hwsf : IsWeaklySumFree 5 (5*q+1) A)
    {y z : Nat} (hy : y ∈ A) (hz : z ∈ A) (hne : y ≠ z) :
    (2*y+z)%5 ≠ A.sum%5 := by
  intro heq
  let B := A.erase y
  let X := B.erase z
  have hzB : z ∈ B := (List.mem_erase_of_ne hne.symm).mpr hz
  have hXlen : X.length = 5*q+1 := by
    dsimp [X, B] at *
    rw [List.length_erase_of_mem hzB, List.length_erase_of_mem hy, hlen]
    omega
  have hperm : A.Perm (y :: z :: X) :=
    (List.perm_cons_erase hy).trans (List.Perm.cons y (List.perm_cons_erase hzB))
  have hnd' : (y :: z :: X).Nodup := hperm.nodup_iff.mp hnd
  have hsum : A.sum = y + z + X.sum := by
    have := perm_sum_eq hperm
    simp only [List.sum_cons] at this
    omega
  apply hwsf
  refine ⟨X,y,hXlen,?_,?_,?_⟩
  · rw [List.nodup_cons] at hnd' ⊢
    exact ⟨fun hm => hnd'.1 (List.mem_cons_of_mem _ hm), (List.nodup_cons.mp hnd'.2).2⟩
  · intro x hx
    apply hperm.mem_iff.mpr
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self _ _
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  · apply mod_cancel_left (y+z) X.sum y 5 (by decide)
    omega

private theorem modFive_find {A : List Nat} {r : Nat} (h : modFiveCount A r > 0) :
    ∃ x ∈ A, x % 5 = r := by
  let B := A.filter fun x => decide (x % 5 = r)
  have hB : B.length > 0 := by
    rw [length_filter_eq_countP]
    exact h
  cases hfilter : B with
  | nil => rw [hfilter] at hB; simp at hB
  | cons x t =>
    have hx : x ∈ B := hfilter ▸ List.mem_cons_self x t
    rw [List.mem_filter] at hx
    exact ⟨x,hx.1,decide_eq_true_iff.mp hx.2⟩

private theorem modFive_find_two {A : List Nat} {r : Nat} (hnd : A.Nodup)
    (h : modFiveCount A r ≥ 2) :
    ∃ x y : Nat, x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ x%5 = r ∧ y%5 = r := by
  let B := A.filter fun x => decide (x % 5 = r)
  have hB : B.length ≥ 2 := by
    rw [length_filter_eq_countP]
    exact h
  cases hfilter : B with
  | nil => rw [hfilter] at hB; simp at hB
  | cons x t =>
    cases t with
    | nil => rw [hfilter] at hB; simp at hB
    | cons y ys =>
      have hx : x ∈ B := hfilter ▸ List.mem_cons_self x (y::ys)
      have hy : y ∈ B := hfilter ▸ List.mem_cons_of_mem x (List.mem_cons_self y ys)
      have hndB : B.Nodup := hnd.filter _
      rw [hfilter, List.nodup_cons] at hndB
      rw [List.mem_filter] at hx hy
      exact ⟨x,y,hx.1,hy.1,fun e => hndB.1 (e ▸ List.mem_cons_self y ys),
        decide_eq_true_iff.mp hx.2,decide_eq_true_iff.mp hy.2⟩

private theorem modFive_count_forbid_same {q : Nat} {A : List Nat} (hnd : A.Nodup)
    (hlen : A.length = 5*q+3) (hwsf : IsWeaklySumFree 5 (5*q+1) A)
    {r : Nat} (heq : (3*r)%5 = A.sum%5) : modFiveCount A r ≤ 1 := by
  apply Classical.byContradiction
  intro h
  rcases modFive_find_two hnd (by omega : modFiveCount A r ≥ 2) with ⟨x,y,hx,hy,hne,hxr,hyr⟩
  exact modFive_forbid_pair hnd hlen hwsf hx hy hne (by omega)

private theorem modFive_count_forbid_diff {q : Nat} {A : List Nat} (hnd : A.Nodup)
    (hlen : A.length = 5*q+3) (hwsf : IsWeaklySumFree 5 (5*q+1) A)
    {r s : Nat} (hne : r ≠ s) (heq : (2*r+s)%5 = A.sum%5) :
    modFiveCount A r = 0 ∨ modFiveCount A s = 0 := by
  by_cases hr : modFiveCount A r = 0
  · exact Or.inl hr
  by_cases hs : modFiveCount A s = 0
  · exact Or.inr hs
  rcases modFive_find (by omega : modFiveCount A r > 0) with ⟨x,hx,hxr⟩
  rcases modFive_find (by omega : modFiveCount A s > 0) with ⟨y,hy,hyr⟩
  exact False.elim (modFive_forbid_pair hnd hlen hwsf hx hy (by omega) (by omega))

private theorem modFive_weight (A : List Nat) :
    A.sum % 5 = (modFiveCount A 1 + 2*modFiveCount A 2 +
      3*modFiveCount A 3 + 4*modFiveCount A 4)%5 := by
  have h := sum_mod_eq_weighted_range 5 (by decide) A
  change _ = (0 * modFiveCount A 0 + (1 * modFiveCount A 1 +
    (2 * modFiveCount A 2 + (3 * modFiveCount A 3 +
      (4 * modFiveCount A 4 + 0))))) % 5 at h
  omega

private theorem modFive_normal {q v0 v1 v2 v3 v4 : Nat}
    (ht : v0+v1+v2+v3+v4 = 5*q+3)
    (hS : (v1+2*v2+3*v3+4*v4)%5=0)
    (h0 : v0 ≤ 1)
    (h13 : v1=0 ∨ v3=0) (h34 : v3=0 ∨ v4=0)
    (h42 : v4=0 ∨ v2=0) (h21 : v2=0 ∨ v1=0) :
    (v2=0 ∧ v3=0 ∧
      (v0=0 ∧ v1%5=4 ∧ v4%5=4 ∨ v0=1 ∧ v1%5=1 ∧ v4%5=1)) ∨
    (v1=0 ∧ v4=0 ∧
      (v0=0 ∧ v2%5=4 ∧ v3%5=4 ∨ v0=1 ∧ v2%5=1 ∧ v3%5=1)) := by
  by_cases h1 : v1=0
  · have h4 : v4=0 := by
      by_cases h4 : v4=0
      · exact h4
      have h2 : v2=0 := h42.resolve_left h4
      have h3 : v3=0 := h34.resolve_right h4
      omega
    refine Or.inr ⟨h1,h4,?_⟩
    have hcong : v2%5=v3%5 := by omega
    have hrem : (v0 + 2*(v2%5))%5=3 := by omega
    have hh : v2%5=0 ∨ v2%5=1 ∨ v2%5=2 ∨ v2%5=3 ∨ v2%5=4 := by omega
    rcases hh with hh | hh | hh | hh | hh <;> rw [hh] at hrem <;> omega
  · have h2 : v2=0 := h21.resolve_right h1
    have h3 : v3=0 := h13.resolve_left h1
    refine Or.inl ⟨h2,h3,?_⟩
    have hcong : v1%5=v4%5 := by omega
    have hrem : (v0 + 2*(v1%5))%5=3 := by omega
    have hh : v1%5=0 ∨ v1%5=1 ∨ v1%5=2 ∨ v1%5=3 ∨ v1%5=4 := by omega
    rcases hh with hh | hh | hh | hh | hh <;> rw [hh] at hrem <;> omega

theorem modFive_extremal_profile {q : Nat} {A : List Nat} (_hq : q ≥ 1)
    (hnd : A.Nodup) (hlen : A.length = 5*q+3)
    (hwsf : IsWeaklySumFree 5 (5*q+1) A) :
    ∃ a b c : Nat, a<5 ∧ b<5 ∧ c<5 ∧ a≠b ∧ a≠c ∧ b≠c ∧
      (a+b)%5=(2*c)%5 ∧
      (modFiveCount A c = 0 ∧ modFiveCount A a %5=4 ∧ modFiveCount A b %5=4 ∨
       modFiveCount A c = 1 ∧ modFiveCount A a %5=1 ∧ modFiveCount A b %5=1) ∧
      (∀ r<5, r≠a → r≠b → r≠c → modFiveCount A r=0) := by
  have hlen' := (modFive_count_sum_eq_length A).trans hlen
  have hsum := modFive_weight A
  have hS : A.sum%5=0 ∨ A.sum%5=3 ∨ A.sum%5=1 ∨ A.sum%5=4 ∨ A.sum%5=2 := by omega
  rcases hS with hS | hS | hS | hS | hS
  · have H := modFive_normal (q := q) (v0 := modFiveCount A 0) (v1 := modFiveCount A 1) (v2 := modFiveCount A 2) (v3 := modFiveCount A 3) (v4 := modFiveCount A 4)
      (by omega) (by omega)
      (modFive_count_forbid_same hnd hlen hwsf (r := 0) (by omega))
      (modFive_count_forbid_diff hnd hlen hwsf (r := 1) (s := 3) (by decide) (by omega))
      (modFive_count_forbid_diff hnd hlen hwsf (r := 3) (s := 4) (by decide) (by omega))
      (modFive_count_forbid_diff hnd hlen hwsf (r := 4) (s := 2) (by decide) (by omega))
      (modFive_count_forbid_diff hnd hlen hwsf (r := 2) (s := 1) (by decide) (by omega))
    rcases H with ⟨h0,h1,hP⟩ | ⟨h0,h1,hP⟩
    · exact ⟨1,4,0,by decide,by decide,by decide,by decide,by decide,by decide,by decide,hP,
        fun r hr ha hb hc => by
          have hh : r = 2 ∨ r = 3 := by omega
          exact hh.elim (fun h => h.symm ▸ h0) (fun h => h.symm ▸ h1)⟩
    · exact ⟨2,3,0,by decide,by decide,by decide,by decide,by decide,by decide,by decide,hP,
        fun r hr ha hb hc => by
          have hh : r = 1 ∨ r = 4 := by omega
          exact hh.elim (fun h => h.symm ▸ h0) (fun h => h.symm ▸ h1)⟩
  · have H := modFive_normal (q := q) (v0 := modFiveCount A 1) (v1 := modFiveCount A 2) (v2 := modFiveCount A 3) (v3 := modFiveCount A 4) (v4 := modFiveCount A 0)
      (by omega) (by omega)
      (modFive_count_forbid_same hnd hlen hwsf (r := 1) (by omega))
      (modFive_count_forbid_diff hnd hlen hwsf (r := 2) (s := 4) (by decide) (by omega))
      (modFive_count_forbid_diff hnd hlen hwsf (r := 4) (s := 0) (by decide) (by omega))
      (modFive_count_forbid_diff hnd hlen hwsf (r := 0) (s := 3) (by decide) (by omega))
      (modFive_count_forbid_diff hnd hlen hwsf (r := 3) (s := 2) (by decide) (by omega))
    rcases H with ⟨h0,h1,hP⟩ | ⟨h0,h1,hP⟩
    · exact ⟨2,0,1,by decide,by decide,by decide,by decide,by decide,by decide,by decide,hP,
        fun r hr ha hb hc => by
          have hh : r = 3 ∨ r = 4 := by omega
          exact hh.elim (fun h => h.symm ▸ h0) (fun h => h.symm ▸ h1)⟩
    · exact ⟨3,4,1,by decide,by decide,by decide,by decide,by decide,by decide,by decide,hP,
        fun r hr ha hb hc => by
          have hh : r = 2 ∨ r = 0 := by omega
          exact hh.elim (fun h => h.symm ▸ h0) (fun h => h.symm ▸ h1)⟩
  · have H := modFive_normal (q := q) (v0 := modFiveCount A 2) (v1 := modFiveCount A 3) (v2 := modFiveCount A 4) (v3 := modFiveCount A 0) (v4 := modFiveCount A 1)
      (by omega) (by omega)
      (modFive_count_forbid_same hnd hlen hwsf (r := 2) (by omega))
      (modFive_count_forbid_diff hnd hlen hwsf (r := 3) (s := 0) (by decide) (by omega))
      (modFive_count_forbid_diff hnd hlen hwsf (r := 0) (s := 1) (by decide) (by omega))
      (modFive_count_forbid_diff hnd hlen hwsf (r := 1) (s := 4) (by decide) (by omega))
      (modFive_count_forbid_diff hnd hlen hwsf (r := 4) (s := 3) (by decide) (by omega))
    rcases H with ⟨h0,h1,hP⟩ | ⟨h0,h1,hP⟩
    · exact ⟨3,1,2,by decide,by decide,by decide,by decide,by decide,by decide,by decide,hP,
        fun r hr ha hb hc => by
          have hh : r = 4 ∨ r = 0 := by omega
          exact hh.elim (fun h => h.symm ▸ h0) (fun h => h.symm ▸ h1)⟩
    · exact ⟨4,0,2,by decide,by decide,by decide,by decide,by decide,by decide,by decide,hP,
        fun r hr ha hb hc => by
          have hh : r = 3 ∨ r = 1 := by omega
          exact hh.elim (fun h => h.symm ▸ h0) (fun h => h.symm ▸ h1)⟩
  · have H := modFive_normal (q := q) (v0 := modFiveCount A 3) (v1 := modFiveCount A 4) (v2 := modFiveCount A 0) (v3 := modFiveCount A 1) (v4 := modFiveCount A 2)
      (by omega) (by omega)
      (modFive_count_forbid_same hnd hlen hwsf (r := 3) (by omega))
      (modFive_count_forbid_diff hnd hlen hwsf (r := 4) (s := 1) (by decide) (by omega))
      (modFive_count_forbid_diff hnd hlen hwsf (r := 1) (s := 2) (by decide) (by omega))
      (modFive_count_forbid_diff hnd hlen hwsf (r := 2) (s := 0) (by decide) (by omega))
      (modFive_count_forbid_diff hnd hlen hwsf (r := 0) (s := 4) (by decide) (by omega))
    rcases H with ⟨h0,h1,hP⟩ | ⟨h0,h1,hP⟩
    · exact ⟨4,2,3,by decide,by decide,by decide,by decide,by decide,by decide,by decide,hP,
        fun r hr ha hb hc => by
          have hh : r = 0 ∨ r = 1 := by omega
          exact hh.elim (fun h => h.symm ▸ h0) (fun h => h.symm ▸ h1)⟩
    · exact ⟨0,1,3,by decide,by decide,by decide,by decide,by decide,by decide,by decide,hP,
        fun r hr ha hb hc => by
          have hh : r = 4 ∨ r = 2 := by omega
          exact hh.elim (fun h => h.symm ▸ h0) (fun h => h.symm ▸ h1)⟩
  · have H := modFive_normal (q := q) (v0 := modFiveCount A 4) (v1 := modFiveCount A 0) (v2 := modFiveCount A 1) (v3 := modFiveCount A 2) (v4 := modFiveCount A 3)
      (by omega) (by omega)
      (modFive_count_forbid_same hnd hlen hwsf (r := 4) (by omega))
      (modFive_count_forbid_diff hnd hlen hwsf (r := 0) (s := 2) (by decide) (by omega))
      (modFive_count_forbid_diff hnd hlen hwsf (r := 2) (s := 3) (by decide) (by omega))
      (modFive_count_forbid_diff hnd hlen hwsf (r := 3) (s := 1) (by decide) (by omega))
      (modFive_count_forbid_diff hnd hlen hwsf (r := 1) (s := 0) (by decide) (by omega))
    rcases H with ⟨h0,h1,hP⟩ | ⟨h0,h1,hP⟩
    · exact ⟨0,3,4,by decide,by decide,by decide,by decide,by decide,by decide,by decide,hP,
        fun r hr ha hb hc => by
          have hh : r = 1 ∨ r = 2 := by omega
          exact hh.elim (fun h => h.symm ▸ h0) (fun h => h.symm ▸ h1)⟩
    · exact ⟨1,2,4,by decide,by decide,by decide,by decide,by decide,by decide,by decide,hP,
        fun r hr ha hb hc => by
          have hh : r = 0 ∨ r = 3 := by omega
          exact hh.elim (fun h => h.symm ▸ h0) (fun h => h.symm ▸ h1)⟩

private def hits (e : Nat × Nat) (r : Nat) : Prop := r = e.1 ∨ r = e.2

private def covers (x y z : Nat × Nat) : Prop :=
  ∀ r < 5, hits x r ∨ hits y r ∨ hits z r

private def overlaps (x y : Nat × Nat) : Prop := ∃ r, hits x r ∧ hits y r

private theorem covers_cycle {x y z : Nat × Nat} (h : covers x y z) : covers y z x := by
  intro r hr
  rcases h r hr with hx | hy | hz
  · exact Or.inr (Or.inr hx)
  · exact Or.inl hy
  · exact Or.inr (Or.inl hz)

private theorem covers_swap {x y z : Nat × Nat} (h : covers x y z) : covers y x z := by
  intro r hr
  rcases h r hr with hx | hy | hz
  · exact Or.inr (Or.inl hx)
  · exact Or.inl hy
  · exact Or.inr (Or.inr hz)

private theorem no_cover_four (a b c d : Nat)
    (hy : ∀ r < 5, r=a ∨ r=b ∨ r=c ∨ r=d) : False := by
  have hs : ∀ r ∈ List.range 5, r ∈ [a,b,c,d] := by
    intro r hr
    simpa using hy r (List.mem_range.mp hr)
  have := nodup_length_le_of_subset (List.nodup_range 5) hs
  simp at this

private theorem overlap_three {e f : Nat × Nat} (h : overlaps e f) :
    ∃ a b c : Nat, ∀ r, hits e r ∨ hits f r → r=a ∨ r=b ∨ r=c := by
  rcases e with ⟨e0,e1⟩
  rcases f with ⟨f0,f1⟩
  rcases h with ⟨x,he,hf⟩
  change x=e0 ∨ x=e1 at he
  change x=f0 ∨ x=f1 at hf
  rcases he with he | he <;> rcases hf with hf | hf
  · exact ⟨e0,e1,f1,fun r h => by
      change (r=e0 ∨ r=e1) ∨ (r=f0 ∨ r=f1) at h
      rw [← hf, he] at h
      rcases h with (h|h)|(h|h)
      all_goals first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inl h | exact Or.inr (Or.inr h)⟩
  · exact ⟨e0,e1,f0,fun r h => by
      change (r=e0 ∨ r=e1) ∨ (r=f0 ∨ r=f1) at h
      rw [← hf, he] at h
      rcases h with (h|h)|(h|h)
      all_goals first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h) | exact Or.inl h⟩
  · exact ⟨e0,e1,f1,fun r h => by
      change (r=e0 ∨ r=e1) ∨ (r=f0 ∨ r=f1) at h
      rw [← hf, he] at h
      rcases h with (h|h)|(h|h)
      all_goals first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h)⟩
  · exact ⟨e0,e1,f0,fun r h => by
      change (r=e0 ∨ r=e1) ∨ (r=f0 ∨ r=f1) at h
      rw [← hf, he] at h
      rcases h with (h|h)|(h|h)
      all_goals first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h) | exact Or.inr (Or.inl h)⟩

private def separated (x y z : Nat × Nat) : Prop :=
  (∀ r, hits x r → ¬hits y r ∧ ¬hits z r) ∧
   (∃ r, hits y r ∧ ¬hits z r) ∧ (∃ r, hits z r ∧ ¬hits y r)

private theorem exists_leaf_of_cover {x y z : Nat × Nat} (H : covers x y z) :
    ∃ r, hits y r ∧ ¬hits z r := by
  classical
  by_cases h0 : hits z y.1
  · by_cases h1 : hits z y.2
    · exfalso
      apply no_cover_four x.1 x.2 z.1 z.2
      intro r hr
      have hh : hits x r ∨ hits z r := by
        rcases H r hr with hx | hy | hz
        · exact Or.inl hx
        · rcases hy with eq | eq
          · exact Or.inr (eq.symm ▸ h0)
          · exact Or.inr (eq.symm ▸ h1)
        · exact Or.inr hz
      rcases hh with (h|h)|(h|h)
      all_goals first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr (Or.inl h)) | exact Or.inr (Or.inr (Or.inr h))
    · exact ⟨y.2,Or.inr rfl,h1⟩
  · exact ⟨y.1,Or.inl rfl,h0⟩

private theorem separated_if_overlap {x y z : Nat × Nat} (H : covers x y z)
    (h : overlaps y z) : separated x y z := by
  refine ⟨?_,exists_leaf_of_cover H,exists_leaf_of_cover (covers_cycle (covers_swap H))⟩
  intro r hr
  have hno : ¬ (hits y r ∨ hits z r) := by
    intro hyz
    rcases overlap_three h with ⟨a,b,c,H3⟩
    rcases hr with he | he
    · apply no_cover_four a b c x.2
      intro v hv
      have k : (hits y v ∨ hits z v) ∨ v=x.2 := by
        rcases H v hv with (hv|hv) | hv | hv
        · exact (hv.trans he.symm).symm ▸ Or.inl hyz
        · exact Or.inr hv
        · exact Or.inl (Or.inl hv)
        · exact Or.inl (Or.inr hv)
      rcases k with k | k
      · rcases H3 v k with e | e | e
        all_goals first | exact Or.inl e | exact Or.inr (Or.inl e) | exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr k))
    · apply no_cover_four a b c x.1
      intro v hv
      have k : (hits y v ∨ hits z v) ∨ v=x.1 := by
        rcases H v hv with (hv|hv) | hv | hv
        · exact Or.inr hv
        · exact (hv.trans he.symm).symm ▸ Or.inl hyz
        · exact Or.inl (Or.inl hv)
        · exact Or.inl (Or.inr hv)
      rcases k with k | k
      · rcases H3 v k with e | e | e
        all_goals first | exact Or.inl e | exact Or.inr (Or.inl e) | exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr k))
  exact ⟨fun hy => hno (Or.inl hy),fun hz => hno (Or.inr hz)⟩

private theorem graph_separated {x y z : Nat × Nat} (H : covers x y z) :
    separated x y z ∨ separated y z x ∨ separated z x y := by
  classical
  by_cases hyz : overlaps y z
  · exact Or.inl (separated_if_overlap H hyz)
  by_cases hzx : overlaps z x
  · exact Or.inr (Or.inl (separated_if_overlap (covers_cycle H) hzx))
  by_cases hxy : overlaps x y
  · exact Or.inr (Or.inr (separated_if_overlap (covers_cycle (covers_cycle H)) hxy))
  refine Or.inl ⟨?_, exists_leaf_of_cover H,exists_leaf_of_cover (covers_cycle (covers_swap H))⟩
  intro r hr
  exact ⟨fun hy => hxy ⟨r,hr,hy⟩,fun hz => hzx ⟨r,hz,hr⟩⟩

private structure FiveRow (q : Nat) (f : Nat → Nat) where
  edge : Nat × Nat
  mid : Nat
  ltA : edge.1 < 5
  ltB : edge.2 < 5
  neAB : edge.1 ≠ edge.2
  ltM : mid < 5
  neAM : edge.1 ≠ mid
  neBM : edge.2 ≠ mid
  total : f edge.1 + f edge.2 + f mid = 5*q+3
  kind : (f mid = 0 ∧ f edge.1 % 5 = 4 ∧ f edge.2 % 5 = 4) ∨
    (f mid = 1 ∧ f edge.1 % 5 = 1 ∧ f edge.2 % 5 = 1)
  other : ∀ r < 5, ¬ hits edge r → r ≠ mid → f r = 0

set_option maxHeartbeats 600000 in
private theorem eq_sum_on_three (f : Nat → Nat) (a b c : Nat)
    (ha : a<5) (hb : b<5) (hc : c<5)
    (hne : a≠b) (hane : a≠c) (hbne : b≠c)
    (hz : ∀ r<5, r≠a → r≠b → r≠c → f r=0) :
    f 0 + f 1 + f 2 + f 3 + f 4 = f a + f b + f c := by
  have hx (r : Nat) (hr : r < 5) : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hx a ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hx b hb with rfl | rfl | rfl | rfl | rfl <;>
    rcases hx c hc with rfl | rfl | rfl | rfl | rfl <;>
    (try omega) <;>
    simp_all (config := {decide := true}) <;> omega

private theorem FiveRow.ofWSF {q : Nat} {A : List Nat} (hq : q ≥ 1)
    (hnd : A.Nodup) (hlen : A.length = 5*q+3) (hwsf : IsWeaklySumFree 5 (5*q+1) A) :
    Nonempty (FiveRow q (modFiveCount A)) := by
  rcases modFive_extremal_profile hq hnd hlen hwsf with ⟨a,b,c,ha,hb,hc,hab,hac,hbc,_,hkind,hother⟩
  have ht := eq_sum_on_three (modFiveCount A) a b c ha hb hc hab hac hbc hother
  have hfull := (modFive_count_sum_eq_length A).trans hlen
  refine ⟨⟨(a,b),c,ha,hb,hab,hc,hac,hbc,ht.symm.trans hfull,hkind,?_⟩⟩
  intro r hr hr' hrc
  exact hother r hr (fun hn => hr' (Or.inl hn)) (fun hn => hr' (Or.inr hn)) hrc

private theorem FiveRow.mid_le {q : Nat} {f : Nat → Nat} (R : FiveRow q f) :
    f R.mid ≤ 1 := by rcases R.kind with h | h <;> omega

private theorem FiveRow.edge_lt {q : Nat} {f : Nat → Nat} (R : FiveRow q f)
    {r : Nat} (hr : hits R.edge r) : r < 5 := by
  change r = R.edge.1 ∨ r = R.edge.2 at hr
  rcases hr with h | h
  · exact h.symm ▸ R.ltA
  · exact h.symm ▸ R.ltB

private theorem FiveRow.away_le {q : Nat} {f : Nat → Nat} (R : FiveRow q f)
    {r : Nat} (hr : r < 5) (hn : ¬hits R.edge r) : f r ≤ 1 := by
  by_cases hm : r=R.mid
  · exact hm.symm ▸ R.mid_le
  · rw [R.other r hr hn hm]; decide

private theorem FiveRow.two_away_sum_le {q : Nat} {f : Nat → Nat} (R : FiveRow q f)
    {a b : Nat} (ha : a < 5) (hb : b < 5) (hab : a ≠ b)
    (hna : ¬hits R.edge a) (hnb : ¬hits R.edge b) :
    f a + f b ≤ 1 := by
  by_cases hm : a = R.mid
  · have hbn : b ≠ R.mid := fun h => hab (hm.trans h.symm)
    have hfa := R.away_le ha hna
    rw [R.other b hb hnb hbn]
    omega
  · have hfb := R.away_le hb hnb
    rw [R.other a ha hna hm]
    omega

private theorem FiveRow.mid_eq_of_pos_away {q : Nat} {f : Nat → Nat} (R : FiveRow q f)
    {r : Nat} (hr : r < 5) (hn : ¬hits R.edge r) (hpos : f r > 0) : r = R.mid := by
  apply Classical.byContradiction
  intro hc
  exact (Nat.ne_of_gt hpos) (R.other r hr hn hc)

private theorem FiveRow.edge_mod_of_pos_away {q : Nat} {f : Nat → Nat} (R : FiveRow q f)
    {r s : Nat} (hr : r < 5) (hn : ¬hits R.edge r) (hpos : f r > 0)
    (hs : hits R.edge s) : f s % 5 = 1 := by
  have he := R.mid_eq_of_pos_away hr hn hpos
  have hp : f R.mid > 0 := he ▸ hpos
  rcases R.kind with h | h
  · omega
  rcases hs with hs | hs
  · exact hs.symm ▸ h.2.1
  · exact hs.symm ▸ h.2.2

private def stockFive (q r : Nat) : Nat := 3*q+1 + (if r=0 then 0 else 1)

private theorem stockFive_bound (q r : Nat) :
    3*q+1 ≤ stockFive q r ∧ stockFive q r ≤ 3*q+2 := by
  unfold stockFive
  split <;> omega

private theorem stockFive_pair (q a b : Nat) (hab : a ≠ b) :
    6*q+3 ≤ stockFive q a + stockFive q b := by
  unfold stockFive
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp [ha,hb] <;> omega

private theorem noThreeWhenOneIsolated
    {q : Nat} {f g h : Nat → Nat} (hq : q ≥ 1)
    (F : FiveRow q f) (G : FiveRow q g) (H : FiveRow q h)
    (hstock : ∀ r < 5, f r + g r + h r = stockFive q r)
    (hs : separated F.edge G.edge H.edge) : False := by
  let a := F.edge.1
  let b := F.edge.2
  have ha : a < 5 := F.ltA
  have hb : b < 5 := F.ltB
  have hab : a ≠ b := F.neAB
  have sa := hs.1 a (Or.inl rfl)
  have sb := hs.1 b (Or.inr rfl)
  have hfa : f a + f b + f F.mid = 5*q+3 := F.total
  have hgb : g a + g b ≤ 1 := G.two_away_sum_le ha hb hab sa.1 sb.1
  have hhb : h a + h b ≤ 1 := H.two_away_sum_le ha hb hab sa.2 sb.2
  have hsa := hstock a ha
  have hsb := hstock b hb
  have hmin := stockFive_pair q a b hab
  have hqle : q ≤ 2 := by omega
  have f_no_leaf (r : Nat) (hr : hits G.edge r ∨ hits H.edge r) :
      ¬hits F.edge r := by
    intro hn
    have hh := hs.1 r hn
    exact hr.elim hh.1 hh.2
  have hleaf_contra_one (r : Nat) (hG : hits G.edge r) (hH : ¬hits H.edge r)
      (hgmod : g r%5=1) (hq1 : q=1) : False := by
    have hr := G.edge_lt hG
    have hf := F.away_le hr (f_no_leaf r (Or.inl hG))
    have hh := H.away_le hr hH
    have ht := stockFive_bound q r
    have he := hstock r hr
    omega
  have hleaf_contra_one' (r : Nat) (hH : hits H.edge r) (hG : ¬hits G.edge r)
      (hhmod : h r%5=1) (hq1 : q=1) : False := by
    have hr := H.edge_lt hH
    have hf := F.away_le hr (f_no_leaf r (Or.inr hH))
    have hg := G.away_le hr hG
    have ht := stockFive_bound q r
    have he := hstock r hr
    omega
  by_cases hq1 : q=1
  · rcases hs.2.1 with ⟨r,hGr,hHr⟩
    rcases hs.2.2 with ⟨s,hHs,hGs⟩
    by_cases hga : g a > 0
    · exact hleaf_contra_one r hGr hHr (G.edge_mod_of_pos_away ha sa.1 hga hGr) hq1
    by_cases hgb' : g b > 0
    · exact hleaf_contra_one r hGr hHr (G.edge_mod_of_pos_away hb sb.1 hgb' hGr) hq1
    by_cases hha' : h a > 0
    · exact hleaf_contra_one' s hHs hGs (H.edge_mod_of_pos_away ha sa.2 hha' hHs) hq1
    have hhb' : h b > 0 := by omega
    exact hleaf_contra_one' s hHs hGs (H.edge_mod_of_pos_away hb sb.2 hhb' hHs) hq1
  · have hq2 : q=2 := by omega
    have hsum : stockFive q a + stockFive q b = 15 := by omega
    have hzero : a=0 ∨ b=0 := by
      unfold stockFive at hsum
      by_cases ha : a=0
      · exact Or.inl ha
      by_cases hb : b=0
      · exact Or.inr hb
      simp [ha,hb] at hsum
      omega
    have hfc0 : f F.mid = 0 := by omega
    have hg1 : g a + g b = 1 := by omega
    have hh1 : h a + h b = 1 := by omega
    rcases hs.2.1 with ⟨r,hGr,hHr⟩
    have hr := G.edge_lt hGr
    have hFr : ¬ hits F.edge r := f_no_leaf r (Or.inl hGr)
    have hra : r ≠ a := fun e => hFr (Or.inl e)
    have hrb : r ≠ b := fun e => hFr (Or.inr e)
    have hr0 : r ≠ 0 := by omega
    have hfr0 : f r = 0 := by
      by_cases hc : r=F.mid
      · exact hc.symm ▸ hfc0
      · exact F.other r hr hFr hc
    have hhr0 : h r = 0 := by
      by_cases hha : h a > 0
      · have ham := H.mid_eq_of_pos_away ha sa.2 hha
        exact H.other r hr hHr (fun h => hra (h.trans ham.symm))
      · have hhb : h b > 0 := by omega
        have hbm := H.mid_eq_of_pos_away hb sb.2 hhb
        exact H.other r hr hHr (fun h => hrb (h.trans hbm.symm))
    have hgr : g r = 8 := by
      have hh := hstock r hr
      simp [stockFive,hr0,hq2,hfr0,hhr0] at hh
      omega
    have hgrm : g r % 5 = 1 := by
      by_cases hga : g a > 0
      · exact G.edge_mod_of_pos_away ha sa.1 hga hGr
      · exact G.edge_mod_of_pos_away hb sb.1 (by omega) hGr
    omega

private theorem noThreeFullProfiles {q : Nat} {f g h : Nat → Nat} (hq : q ≥ 1)
    (F : FiveRow q f) (G : FiveRow q g) (H : FiveRow q h)
    (hstock : ∀ r < 5, f r + g r + h r = stockFive q r) : False := by
  have hcover : covers F.edge G.edge H.edge := by
    intro r hr
    apply Classical.byContradiction
    intro hn
    have hF := F.away_le hr (fun h => hn (Or.inl h))
    have hG := G.away_le hr (fun h => hn (Or.inr (Or.inl h)))
    have hH := H.away_le hr (fun h => hn (Or.inr (Or.inr h)))
    have hbound := stockFive_bound q r
    have ht := hstock r hr
    omega
  rcases graph_separated hcover with hsep | hsep | hsep
  · exact noThreeWhenOneIsolated hq F G H hstock hsep
  · exact noThreeWhenOneIsolated hq G H F (fun r hr => by have := hstock r hr; omega) hsep
  · exact noThreeWhenOneIsolated hq H F G (fun r hr => by have := hstock r hr; omega) hsep

private theorem modFive_countP_filter_comm (p q : Nat → Bool) (L : List Nat) :
    (L.filter q).countP p = (L.filter p).countP q := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    cases hp : p a <;> cases hq : q a <;> simp [List.countP_cons, hp, hq, ih]

private theorem modFive_countP_partition_fin (k : Nat) (χ : Nat → Fin k) (L : List Nat)
    (p : Nat → Bool) :
    ((List.range k).map (fun c => (L.filter (fun x => decide ((χ x).val = c))).countP p)).sum =
      L.countP p := by
  have h1 : ∀ c, (L.filter (fun x => decide ((χ x).val = c))).countP p =
      ((L.filter p).filter (fun x => decide ((χ x).val = c))).length := by
    intro c
    rw [length_filter_eq_countP, modFive_countP_filter_comm p (fun x => decide ((χ x).val = c)) L]
  have hmap : (List.range k).map (fun c => (L.filter (fun x => decide ((χ x).val = c))).countP p) =
      (List.range k).map (fun c => ((L.filter p).filter (fun x => decide ((χ x).val = c))).length) := by
    congr 1; ext c; exact h1 c
  rw [hmap, sum_filter_range_fin k χ (L.filter p), length_filter_eq_countP]

theorem ws5_upper_three (q : Nat) (hq : q ≥ 1) :
    ¬ HasValidColoring 5 3 (5*q+1) (3*(5*q+3)) := by
  intro ⟨χ,hχ⟩
  let n := 3*(5*q+3)
  let L := natRange1 n
  let row : Nat → List Nat := fun c => L.filter (fun x => decide ((χ x).val = c))
  have hnd c : (row c).Nodup := (natRange1_nodup n).filter _
  have hWSF (c : Nat) (hc : c < 3) : IsWeaklySumFree 5 (5*q+1) (row c) := by
    intro ⟨X,y,hlen,hnd,hsub,heq⟩
    apply hχ ⟨c,hc⟩
    refine ⟨X,y,hlen,hnd,fun a ha => ?_,heq⟩
    have hl := hsub a ha
    rw [List.mem_filter] at hl
    have hin := mem_natRange1_iff.mp hl.1
    exact ⟨hin.1,hin.2,Fin.ext (decide_eq_true_iff.mp hl.2)⟩
  have hlen (c : Nat) (hc : c < 3) : (row c).length ≤ 5*q+3 :=
    modFive_class_len_le hq (hnd c) (hWSF c hc)
  have ht := sum_filter_range_fin 3 χ L
  change (row 0).length + ((row 1).length + ((row 2).length + 0)) = L.length at ht
  have hL : L.length = n := by simp [L,natRange1]
  rw [hL] at ht
  have h0 := hlen 0 (by decide)
  have h1 := hlen 1 (by decide)
  have h2 := hlen 2 (by decide)
  have L0 : (row 0).length = 5*q+3 := by dsimp [n] at ht; omega
  have L1 : (row 1).length = 5*q+3 := by dsimp [n] at ht; omega
  have L2 : (row 2).length = 5*q+3 := by dsimp [n] at ht; omega
  obtain ⟨F⟩ := FiveRow.ofWSF hq (hnd 0) L0 (hWSF 0 (by decide))
  obtain ⟨G⟩ := FiveRow.ofWSF hq (hnd 1) L1 (hWSF 1 (by decide))
  obtain ⟨H⟩ := FiveRow.ofWSF hq (hnd 2) L2 (hWSF 2 (by decide))
  refine noThreeFullProfiles hq F G H (fun r hr => ?_)
  have hp := modFive_countP_partition_fin 3 χ L (fun x => decide (x % 5 = r))
  change modFiveCount (row 0) r + (modFiveCount (row 1) r + (modFiveCount (row 2) r + 0)) =
    resCount n 5 r at hp
  rw [resCount_formula n 5 r (by decide) hr] at hp
  unfold stockFive
  dsimp [n] at hp
  by_cases h : r=0
  · simp [h] at hp ⊢
    omega
  · have hb : 1 ≤ r ∧ r ≤ (3*(5*q+3)) % 5 := by omega
    rw [if_pos hb] at hp
    simp [h]
    omega

end ModularWeakSchur