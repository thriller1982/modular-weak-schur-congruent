import ModularWeakSchur.Defs

/-!
# First-Principles Proof of the Erdős–Ginzburg–Ziv Theorem

This module proves the weighted Erdős–Ginzburg–Ziv theorem (`egz_weighted`)
and its unweighted corollary (`egz`) in pure Lean 4.14 without Mathlib.
-/

namespace ModularWeakSchur

/-- Primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

private theorem sum_append_eq (A B : List Nat) : (A ++ B).sum = A.sum + B.sum := by
  induction A with
  | nil => simp
  | cons a t ih => simp [List.sum_cons, ih, Nat.add_assoc]

private theorem dvd_right_of_dvd_add {p x y : Nat} (hsum : p ∣ x + y) (hx : p ∣ x) :
    p ∣ y := by
  rcases hsum with ⟨c1, hc1⟩
  rcases hx with ⟨c2, hc2⟩
  refine ⟨c1 - c2, ?_⟩
  rw [Nat.mul_sub_left_distrib, ← hc1, ← hc2]
  omega

private theorem eq_zero_of_dvd_lt {p x : Nat} (hdvd : p ∣ x) (hlt : x < p) : x = 0 := by
  rcases hdvd with ⟨q, hq⟩
  cases q with
  | zero => simpa using hq
  | succ q' =>
    have hge : p * 1 ≤ p * (q' + 1) := Nat.mul_le_mul_left p (by omega)
    rw [Nat.mul_one] at hge
    omega

private theorem dvd_mul_of_lt_prime {p a : Nat} (hp : IsPrime p) :
    ∀ k : Nat, k ≤ a → 0 < k → k < p → ∀ b : Nat, p ∣ k * b → p ∣ b := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hka hk0 hkp b hpb
    let r := p % k
    let q := p / k
    have hdiv : k * q + r = p := Nat.div_add_mod p k
    have hrlt : r < k := Nat.mod_lt p hk0
    by_cases hr0 : r = 0
    · rw [hr0, Nat.add_zero] at hdiv
      have hkp_dvd : k ∣ p := ⟨q, hdiv.symm⟩
      rcases hp.2 k hkp_dvd with rfl | rfl
      · simpa using hpb
      · omega
    · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
      have h1 : p * b = q * (k * b) + r * b := by
        calc
          p * b = (k * q + r) * b := by rw [hdiv]
          _ = (k * q) * b + r * b := Nat.add_mul (k * q) r b
          _ = q * (k * b) + r * b := by rw [Nat.mul_comm k q, Nat.mul_assoc]
      have hpb_dvd : p ∣ p * b := Nat.dvd_mul_right p b
      have hqb_dvd : p ∣ q * (k * b) := Nat.dvd_trans hpb (Nat.dvd_mul_left (k * b) q)
      have hrb_dvd : p ∣ r * b := dvd_right_of_dvd_add (h1 ▸ hpb_dvd) hqb_dvd
      exact ih r hrlt (Nat.le_trans (Nat.le_of_lt hrlt) hka) hrpos (Nat.lt_trans hrlt hkp) b hrb_dvd

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  · right
    have hp0 : 0 < p := by have := hp.1; omega
    let r := a % p
    have hrlt : r < p := Nat.mod_lt a hp0
    have hr0 : r ≠ 0 := fun h => hpa (Nat.dvd_of_mod_eq_zero h)
    have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
    let q := a / p
    have hdiv : p * q + r = a := Nat.div_add_mod a p
    have h1 : a * b = p * (q * b) + r * b := by
      calc
        a * b = (p * q + r) * b := by rw [hdiv]
        _ = (p * q) * b + r * b := Nat.add_mul (p * q) r b
        _ = p * (q * b) + r * b := by rw [Nat.mul_assoc]
    have hpqb : p ∣ p * (q * b) := Nat.dvd_mul_right p (q * b)
    have hrb : p ∣ r * b := dvd_right_of_dvd_add (h1 ▸ hdvd) hpqb
    exact dvd_mul_of_lt_prime hp r (Nat.le_refl r) hrpos hrlt b hrb

private theorem mod_add_cancel_self {a b p : Nat} (hb : b < p)
    (h : (a + b) % p = a % p) : b = 0 := by
  have hp0 : 0 < p := by omega
  have h1 : (a % p + b) % p = a % p := by
    have h2 : (a + b) % p = (a % p + b % p) % p := Nat.add_mod a b p
    rw [Nat.mod_eq_of_lt hb] at h2
    rw [← h2]
    exact h
  have hr : a % p < p := Nat.mod_lt a hp0
  by_cases hsum : a % p + b < p
  · rw [Nat.mod_eq_of_lt hsum] at h1
    omega
  · have hlt2 : a % p + b - p < p := by omega
    have hmod_sub : (a % p + b) % p = (a % p + b - p) % p := by
      have heq : a % p + b = (a % p + b - p) + p := by omega
      exact (congrArg (· % p) heq).trans (Nat.add_mod_right _ _)
    rw [hmod_sub, Nat.mod_eq_of_lt hlt2] at h1
    omega

private theorem shift_mod_inj_le {p s₀ d t₁ t₂ : Nat}
    (hp : IsPrime p) (hd : d % p ≠ 0) (_ht₁ : t₁ < p) (ht₂ : t₂ < p) (hle : t₁ ≤ t₂)
    (heq : (s₀ + t₁ * d) % p = (s₀ + t₂ * d) % p) : t₁ = t₂ := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hdiff : ((t₂ - t₁) * d) % p = 0 := by
    have hadd : s₀ + t₂ * d = s₀ + t₁ * d + (t₂ - t₁) * d := by
      have hsub : t₁ + (t₂ - t₁) = t₂ := Nat.add_sub_of_le hle
      calc
        s₀ + t₂ * d = s₀ + (t₁ + (t₂ - t₁)) * d := by rw [hsub]
        _ = s₀ + (t₁ * d + (t₂ - t₁) * d) := by rw [Nat.add_mul]
        _ = s₀ + t₁ * d + (t₂ - t₁) * d := by omega
    have hmod : (s₀ + t₁ * d + ((t₂ - t₁) * d) % p) % p = (s₀ + t₁ * d) % p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← hadd, heq]
    exact mod_add_cancel_self (Nat.mod_lt _ hp0) hmod
  have hdvd : p ∣ (t₂ - t₁) * d := Nat.dvd_of_mod_eq_zero hdiff
  rcases prime_dvd_mul hp hdvd with ht_dvd | hd_dvd
  · have hz : t₂ - t₁ = 0 := eq_zero_of_dvd_lt ht_dvd (by omega)
    omega
  · exact absurd (Nat.mod_eq_zero_of_dvd hd_dvd) hd

private theorem shift_mod_inj {p s₀ d t₁ t₂ : Nat}
    (hp : IsPrime p) (hd : d % p ≠ 0) (ht₁ : t₁ < p) (ht₂ : t₂ < p)
    (heq : (s₀ + t₁ * d) % p = (s₀ + t₂ * d) % p) : t₁ = t₂ := by
  by_cases hle : t₁ ≤ t₂
  · exact shift_mod_inj_le hp hd ht₁ ht₂ hle heq
  · exact (shift_mod_inj_le hp hd ht₂ ht₁ (by omega) heq.symm).symm

private theorem nodup_of_getElem_inj {α : Type} (L : List α)
    (hinj : ∀ (i j : Nat) (hi : i < L.length) (hj : j < L.length), i < j → L[i] ≠ L[j]) :
    L.Nodup := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hx
      rcases List.mem_iff_getElem.mp hx with ⟨j, hj, hget⟩
      have hne := hinj 0 (j + 1) (by simp) (by simp; omega) (by omega)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hne
      exact hne hget.symm
    · apply ih
      intro i j hi hj hij
      have hne := hinj (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)
      simpa only [List.getElem_cons_succ] using hne

private theorem getElem_ne_of_nodup {α : Type} {L : List α} (hnd : L.Nodup)
    {i j : Nat} (hi : i < L.length) (hj : j < L.length) (hij : i < j) :
    L[i] ≠ L[j] := by
  induction L generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        intro heq
        exact hnd.1 (heq ▸ List.getElem_mem _)
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact ih hnd.2 (by simp at hi; omega) (by simp at hj; omega) (by omega)

private theorem nodup_map_shift {p s₀ d : Nat} (hp : IsPrime p) (hd : d % p ≠ 0) :
    ((List.range p).map (fun t => (s₀ + t * d) % p)).Nodup := by
  apply nodup_of_getElem_inj
  intro i j hi hj hij
  rw [List.length_map, List.length_range] at hi hj
  simp only [List.getElem_map, List.getElem_range]
  intro heq
  exact absurd (shift_mod_inj hp hd hi hj heq) (Nat.ne_of_lt hij)

private theorem shift_exists_new {p d : Nat} (hp : IsPrime p) (hd : d % p ≠ 0)
    {S : List Nat} (hnd : S.Nodup) (hbd : ∀ s ∈ S, s < p)
    (hpos : 1 ≤ S.length) (hlt : S.length < p) :
    ∃ s ∈ S, (s + d) % p ∉ S := by
  exact Classical.byContradiction fun hno => by
    have hclosed : ∀ s ∈ S, (s + d) % p ∈ S := fun s hs =>
      Classical.byContradiction fun hnot => hno ⟨s, hs, hnot⟩
    cases S with
    | nil => simp at hpos
    | cons s₀ S' =>
      have hs₀ : s₀ ∈ s₀ :: S' := List.mem_cons_self s₀ S'
      have hs₀_lt : s₀ < p := hbd s₀ hs₀
      have hreach : ∀ t : Nat, (s₀ + t * d) % p ∈ s₀ :: S' := by
        intro t
        induction t with
        | zero =>
          simp only [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hs₀_lt]
          exact hs₀
        | succ t ih =>
          have hstep := hclosed ((s₀ + t * d) % p) ih
          have hmod_eq : ((s₀ + t * d) % p + d) % p = (s₀ + (t + 1) * d) % p := by
            rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [hmod_eq] at hstep
          exact hstep
      have hsub : ∀ x ∈ (List.range p).map (fun t => (s₀ + t * d) % p), x ∈ s₀ :: S' := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
        exact hreach t
      have hle := nodup_length_le_of_subset (nodup_map_shift hp hd) hsub
      rw [List.length_map, List.length_range] at hle
      omega

/-! ### Insertion sort keyed by residue -/

private def insertBy {α : Type} (key : α → Nat) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: insertBy key x ys

private def isort {α : Type} (key : α → Nat) : List α → List α
  | [] => []
  | x :: xs => insertBy key x (isort key xs)

private theorem insertBy_perm {α : Type} (key : α → Nat) (x : α) (L : List α) :
    (insertBy key x L).Perm (x :: L) := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [insertBy]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap y x ys).symm

private theorem isort_perm {α : Type} (key : α → Nat) (L : List α) :
    (isort key L).Perm L := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    exact (insertBy_perm key x (isort key xs)).trans (List.Perm.cons x ih)

private theorem insertBy_pairwise {α : Type} (key : α → Nat) (x : α) {L : List α}
    (hL : L.Pairwise (fun a b => key a ≤ key b)) :
    (insertBy key x L).Pairwise (fun a b => key a ≤ key b) := by
  induction L with
  | nil => simp [insertBy]
  | cons y ys ih =>
    simp only [insertBy]
    split
    case isTrue hxy =>
      rw [List.pairwise_cons]
      refine ⟨?_, hL⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzys
      · exact hxy
      · exact Nat.le_trans hxy ((List.pairwise_cons.mp hL).1 z hzys)
    case isFalse hxy =>
      rw [List.pairwise_cons] at hL ⊢
      refine ⟨?_, ih hL.2⟩
      intro z hz
      have hmem : z ∈ x :: ys := (insertBy_perm key x ys).mem_iff.mp hz
      rcases List.mem_cons.mp hmem with rfl | hzys
      · omega
      · exact hL.1 z hzys

private theorem isort_pairwise {α : Type} (key : α → Nat) (L : List α) :
    (isort key L).Pairwise (fun a b => key a ≤ key b) := by
  induction L with
  | nil => simp [isort]
  | cons x xs ih => exact insertBy_pairwise key x ih

private theorem pairwise_le_getElem {α : Type} (key : α → Nat) {L : List α}
    (hL : L.Pairwise (fun a b => key a ≤ key b)) :
    ∀ {i j : Nat} (hi : i < L.length) (hj : j < L.length), i ≤ j → key L[i] ≤ key L[j] := by
  induction L with
  | nil => intro i j hi; simp at hi
  | cons x xs ih =>
    rw [List.pairwise_cons] at hL
    intro i j hi hj hij
    cases i with
    | zero =>
      cases j with
      | zero => exact Nat.le_refl _
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact hL.1 _ (List.getElem_mem _)
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact ih hL.2 (by simp at hi; omega) (by simp at hj; omega) (by omega)

/-! ### List slice helpers -/

private theorem take_add_one_getElem {α : Type} (L : List α) (k : Nat) (hk : k < L.length) :
    L.take (k + 1) = L.take k ++ [L[k]] := by
  induction L generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
      congr 1
      exact ih k' (by simp at hk; omega)

private theorem take_eq_self_of_le {α : Type} (L : List α) (n : Nat) (hn : L.length ≤ n) :
    L.take n = L := by
  induction L generalizing n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => simp at hn
    | succ n' =>
      simp only [List.take_succ_cons]
      congr 1
      exact ih n' (by simp at hn; omega)

private theorem perm_flatten_of_perm {α : Type} {As Bs : List (List α)}
    (h : As.Perm Bs) : As.flatten.Perm Bs.flatten := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons a _ ih => simp only [List.flatten_cons]; exact ih.append_left a
  | swap a b l =>
    simp only [List.flatten_cons, ← List.append_assoc]
    exact (List.perm_append_comm.append_right l.flatten)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem take_drop_perm_slice {α : Type} (P : List α) (i p : Nat) :
    P.Perm ((P.drop i).take p ++ (P.take i ++ P.drop (i + p))) := by
  have h1 : P = P.take i ++ P.drop i := (List.take_append_drop i P).symm
  have h2 : P.drop i = (P.drop i).take p ++ (P.drop i).drop p :=
    (List.take_append_drop p (P.drop i)).symm
  have h3 : (P.drop i).drop p = P.drop (i + p) := by
    rw [List.drop_drop, Nat.add_comm]
  rw [h3] at h2
  have h4 : P = P.take i ++ ((P.drop i).take p ++ P.drop (i + p)) :=
    h1.trans (congrArg (P.take i ++ ·) h2)
  have h5 : (P.take i ++ ((P.drop i).take p ++ P.drop (i + p))).Perm
      ((P.drop i).take p ++ (P.take i ++ P.drop (i + p))) := by
    have ha : ((P.take i ++ (P.drop i).take p) ++ P.drop (i + p)).Perm
        (((P.drop i).take p ++ P.take i) ++ P.drop (i + p)) :=
      List.perm_append_comm.append_right (P.drop (i + p))
    simpa [List.append_assoc] using ha
  exact (List.Perm.of_eq h4).trans h5

private theorem sum_replicate_eq (p c : Nat) : (List.replicate p c).sum = p * c := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [List.replicate_succ, List.sum_cons, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem sum_mod_eq_zero_of_const_mod {α : Type} (w : α → Nat) (p c : Nat)
    (Z : List α) (hlen : Z.length = p) (hconst : ∀ x ∈ Z, w x % p = c) :
    (Z.map w).sum % p = 0 := by
  have hmap : (Z.map w).map (· % p) = List.replicate p c := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_replicate]
      exact hconst _ (List.getElem_mem _)
  rw [sum_mod_eq_map_mod_sum, hmap, sum_replicate_eq]
  exact Nat.mul_mod_right p c

private theorem exists_drop_last_eq_singleton {α : Type} (P : List α) (n : Nat)
    (hlen : P.length = n + 1) : P.drop n = [P[n]'(by omega)] := by
  apply List.ext_getElem
  · simp [hlen]; omega
  · intro i hi1 hi2
    simp only [List.length_singleton] at hi2
    have hi0 : i = 0 := by omega
    subst hi0
    simp

private theorem perm_pool_step {α : Type} (A B C : List α) (a b : α) :
    ((A ++ [a]) ++ (B ++ [b]) ++ C).Perm (a :: b :: (A ++ B ++ C)) := by
  have h1 : ((A ++ [a]) ++ (B ++ [b]) ++ C).Perm (a :: (A ++ (B ++ [b]) ++ C)) := by
    have ha : (A ++ a :: ((B ++ [b]) ++ C)).Perm (a :: (A ++ ((B ++ [b]) ++ C))) := List.perm_middle
    simp only [List.append_assoc] at ha ⊢
    exact ha
  have h2 : (A ++ (B ++ [b]) ++ C).Perm (b :: (A ++ B ++ C)) := by
    have hb : ((A ++ B) ++ b :: C).Perm (b :: ((A ++ B) ++ C)) := List.perm_middle
    simp only [List.append_assoc] at hb ⊢
    exact hb
  exact h1.trans (List.Perm.cons a h2)

private theorem slice_const_sum_mod_zero {α : Type} (p : Nat) (hp0 : 0 < p) (w : α → Nat) (P : List α)
    (hPsorted : P.Pairwise (fun a b => w a % p ≤ w b % p))
    (i : Nat) (hi_end : i + p ≤ P.length)
    (heq : w (P[i]'(by omega)) % p = w (P[i + p - 1]'(by omega)) % p) :
    (((P.drop i).take p).map w).sum % p = 0 := by
  have hlen_slice : ((P.drop i).take p).length = p := by
    rw [List.length_take, List.length_drop]
    exact Nat.min_eq_left (by omega)
  apply sum_mod_eq_zero_of_const_mod w p (w (P[i]'(by omega)) % p) _ hlen_slice
  intro x hx
  rcases List.mem_iff_getElem.mp hx with ⟨t, ht, rfl⟩
  rw [hlen_slice] at ht
  have hit_lt : i + t < P.length := by omega
  simp only [List.getElem_take, List.getElem_drop]
  have hle1 : w (P[i]'(by omega)) % p ≤ w (P[i + t]) % p :=
    pairwise_le_getElem (fun a => w a % p) hPsorted (by omega) hit_lt (by omega)
  have hle2 : w (P[i + t]) % p ≤ w (P[i + p - 1]'(by omega)) % p :=
    pairwise_le_getElem (fun a => w a % p) hPsorted hit_lt (by omega) (by omega)
  omega

private theorem getElem_congr_idx {α : Type} {L : List α} {i j : Nat}
    (h : i = j) (hi : i < L.length) (hj : j < L.length) : L[i] = L[j] := by
  subst h
  rfl

private theorem mod_add_left_mod (x y p : Nat) : (x % p + y) % p = (x + y) % p := by
  rw [Nat.add_mod (x % p) y p, Nat.mod_mod]
  exact (Nat.add_mod x y p).symm

private theorem mod_add_right_mod (x y p : Nat) : (x + y % p) % p = (x + y) % p := by
  rw [Nat.add_mod x (y % p) p, Nat.mod_mod]
  exact (Nat.add_mod x y p).symm

/-! ### Prime case of EGZ -/

private theorem egz_prime_sorted {α : Type} (p : Nat) (hp : IsPrime p) (w : α → Nat)
    (P : List α) (hPlen : P.length = 2 * p - 1)
    (hPsorted : P.Pairwise (fun a b => w a % p ≤ w b % p)) :
    ∃ Z W' : List α, P.Perm (Z ++ W') ∧ Z.length = p ∧ (Z.map w).sum % p = 0 := by
  have hp2 : p ≥ 2 := hp.1
  have hp0 : 0 < p := by omega
  by_cases hmatch : ∃ i : Nat, ∃ _ : i < p - 1,
      w (P[i]'(by omega)) % p = w (P[i + p - 1]'(by omega)) % p
  · rcases hmatch with ⟨i, hi, heq⟩
    refine ⟨(P.drop i).take p, P.take i ++ P.drop (i + p), take_drop_perm_slice P i p, ?_, ?_⟩
    · simp only [List.length_take, List.length_drop, hPlen]
      omega
    · exact slice_const_sum_mod_zero p hp0 w P hPsorted i (by omega) heq
  · have hne : ∀ i : Nat, (hi : i < p - 1) →
        w (P[i]'(by omega)) % p ≠ w (P[i + p - 1]'(by omega)) % p := by
      intro i hi heq
      exact hmatch ⟨i, hi, heq⟩
    let As := P.take (p - 1)
    let Bs := (P.drop (p - 1)).take (p - 1)
    let z := P[2 * p - 2]'(by omega)
    have hAs_len : As.length = p - 1 := by simp [As, hPlen]; omega
    have hBs_len : Bs.length = p - 1 := by simp [Bs, hPlen]; omega
    have hP_decomp : P = As ++ Bs ++ [z] := by
      have h1 : P = P.take (p - 1) ++ P.drop (p - 1) := (List.take_append_drop _ _).symm
      have h2 : P.drop (p - 1) = (P.drop (p - 1)).take (p - 1) ++ (P.drop (p - 1)).drop (p - 1) :=
        (List.take_append_drop _ _).symm
      have h3 : (P.drop (p - 1)).drop (p - 1) = P.drop (2 * p - 2) := by
        rw [List.drop_drop]; congr 1; omega
      have h4 : P.drop (2 * p - 2) = [z] :=
        exists_drop_last_eq_singleton P (2 * p - 2) (by omega)
      rw [h3, h4] at h2
      have h5 : P = P.take (p - 1) ++ ((P.drop (p - 1)).take (p - 1) ++ [z]) :=
        h1.trans (congrArg (P.take (p - 1) ++ ·) h2)
      simpa [As, Bs, List.append_assoc] using h5
    have hbuild : ∀ k : Nat, k ≤ p - 1 →
        ∃ R : List (Nat × List α),
          (R.map Prod.fst).Nodup ∧
          R.length = k + 1 ∧
          ∀ rc ∈ R,
            rc.1 < p ∧
            rc.2.length = k + 1 ∧
            (rc.2.map w).sum % p = rc.1 ∧
            ∃ W' : List α, (As.take k ++ Bs.take k ++ [z]).Perm (rc.2 ++ W') := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨[(w z % p, [z])], ?_, ?_, ?_⟩
        · simp
        · simp
        · intro rc hrc
          simp only [List.mem_singleton] at hrc
          subst hrc
          refine ⟨Nat.mod_lt _ hp0, rfl, ?_, [], ?_⟩
          · simp
          · simp
      | succ k ih =>
        intro hk_le
        have hk_lt : k < p - 1 := by omega
        rcases ih (by omega) with ⟨R, hRnd, hRlen, hRprop⟩
        let a := As[k]'(by rw [hAs_len]; exact hk_lt)
        let b := Bs[k]'(by rw [hBs_len]; exact hk_lt)
        have ha_eq : a = P[k]'(by omega) := by
          simp [a, As, List.getElem_take]
        have hb_eq : b = P[k + p - 1]'(by omega) := by
          simp only [b, Bs, List.getElem_take, List.getElem_drop]
          exact getElem_congr_idx
            ((Nat.add_comm (p - 1) k).trans (Nat.add_sub_assoc (by omega : 1 ≤ p) k).symm) _ _
        have hdiff_ab : w a % p ≠ w b % p := by
          rw [ha_eq, hb_eq]
          exact hne k hk_lt
        let da := w a % p
        let db := w b % p
        let d := (db + p - da) % p
        have hda_lt : da < p := Nat.mod_lt _ hp0
        have hdb_lt : db < p := Nat.mod_lt _ hp0
        have hd_ne : d % p ≠ 0 := by
          change ((db + p - da) % p) % p ≠ 0
          rw [Nat.mod_mod]
          intro h0
          have hdiv : p ∣ db + p - da := Nat.dvd_of_mod_eq_zero h0
          have hle_sum : db + p - da < 2 * p := by omega
          have hpos_sum : 0 < db + p - da := by omega
          rcases hdiv with ⟨q, hq⟩
          rcases (by omega : q = 0 ∨ q = 1 ∨ q ≥ 2) with rfl | rfl | hq2
          · rw [Nat.mul_zero] at hq; omega
          · rw [Nat.mul_one] at hq; omega
          · have hge2 : p * 2 ≤ p * q := Nat.mul_le_mul_left p hq2
            rw [hq, Nat.mul_comm 2 p] at hle_sum
            omega
        have hda_d : (da + d) % p = db := by
          change (da + (db + p - da) % p) % p = db
          rw [mod_add_right_mod]
          have hsum : da + (db + p - da) = db + p := by omega
          rw [hsum, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt hdb_lt
        let S := R.map Prod.fst
        have hS_pos : 1 ≤ S.length := by simp [S, hRlen]
        have hS_lt : S.length < p := by
          rw [List.length_map, hRlen]
          exact Nat.lt_of_lt_of_le (Nat.succ_lt_succ hk_lt) (Nat.le_of_eq (Nat.sub_add_cancel (by omega : 1 ≤ p)))
        have hS_bd : ∀ s ∈ S, s < p := by
          intro s hs
          rcases List.mem_map.mp hs with ⟨rc, hrc, rfl⟩
          exact (hRprop rc hrc).1
        rcases shift_exists_new hp hd_ne hRnd hS_bd hS_pos hS_lt with ⟨s₀, hs₀S, hs₀_new⟩
        rcases List.mem_map.mp hs₀S with ⟨⟨r₀, C₀⟩, hrc₀, hrs₀⟩
        have hr₀_eq : r₀ = s₀ := hrs₀
        let R' := R.map (fun rc => ((rc.1 + da) % p, a :: rc.2))
        let new_r := (s₀ + db) % p
        refine ⟨(new_r, b :: C₀) :: R', ?_, ?_, ?_⟩
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ?_⟩
          · intro hmem
            rw [List.mem_map] at hmem
            rcases hmem with ⟨rc', hrc', hreq⟩
            rw [List.mem_map] at hrc'
            rcases hrc' with ⟨⟨r₁, C₁⟩, hrc₁R, rfl⟩
            dsimp only at hreq
            have hr₁S : r₁ ∈ S := List.mem_map.mpr ⟨(r₁, C₁), hrc₁R, rfl⟩
            have hr₁_lt : r₁ < p := hS_bd r₁ hr₁S
            have h1 : (s₀ + da + d) % p = (r₁ + da) % p := by
              calc
                (s₀ + da + d) % p = (s₀ + (da + d)) % p := by rw [Nat.add_assoc]
                _ = (s₀ + (da + d) % p) % p := (mod_add_right_mod s₀ (da + d) p).symm
                _ = (s₀ + db) % p := by rw [hda_d]
                _ = (r₁ + da) % p := hreq.symm
            have hcancel : (s₀ + d) % p = r₁ % p := by
              have hmod1 : (s₀ + da + d) % p = ((s₀ + d) + da) % p := by
                congr 1; omega
              rw [hmod1] at h1
              have hsub1 : (((s₀ + d) + da) % p + (p - da)) % p =
                  ((r₁ + da) % p + (p - da)) % p := by rw [h1]
              rw [mod_add_left_mod, mod_add_left_mod] at hsub1
              have hs1 : (s₀ + d) + da + (p - da) = (s₀ + d) + p := by omega
              have hs2 : r₁ + da + (p - da) = r₁ + p := by omega
              rw [hs1, hs2, Nat.add_mod_right, Nat.add_mod_right] at hsub1
              exact hsub1
            rw [Nat.mod_eq_of_lt hr₁_lt] at hcancel
            exact hs₀_new (hcancel ▸ hr₁S)
          · have hmap_eq : R'.map Prod.fst = S.map (fun r => (r + da) % p) := by
              simp [R', S, List.map_map, Function.comp_def]
            rw [hmap_eq]
            apply nodup_of_getElem_inj
            intro i j hi_len hj_len hij
            rw [List.length_map] at hi_len hj_len
            simp only [List.getElem_map]
            intro heq
            have hsi : S[i] < p := hS_bd S[i] (List.getElem_mem _)
            have hsj : S[j] < p := hS_bd S[j] (List.getElem_mem _)
            have hcan : S[i] % p = S[j] % p := by
              have hsub : ((S[i] + da) % p + (p - da)) % p = ((S[j] + da) % p + (p - da)) % p := by
                rw [heq]
              rw [mod_add_left_mod, mod_add_left_mod] at hsub
              have ha1 : S[i] + da + (p - da) = S[i] + p := by omega
              have ha2 : S[j] + da + (p - da) = S[j] + p := by omega
              rw [ha1, ha2, Nat.add_mod_right, Nat.add_mod_right] at hsub
              exact hsub
            rw [Nat.mod_eq_of_lt hsi, Nat.mod_eq_of_lt hsj] at hcan
            exact getElem_ne_of_nodup hRnd (by simpa [S] using hi_len) (by simpa [S] using hj_len) hij hcan
        · simp [R', hRlen]
        · intro rc hrc
          have hAs_take_step : As.take (k + 1) = As.take k ++ [a] :=
            take_add_one_getElem As k (by rw [hAs_len]; exact hk_lt)
          have hBs_take_step : Bs.take (k + 1) = Bs.take k ++ [b] :=
            take_add_one_getElem Bs k (by rw [hBs_len]; exact hk_lt)
          have hpool : (As.take (k + 1) ++ Bs.take (k + 1) ++ [z]).Perm
              (a :: b :: (As.take k ++ Bs.take k ++ [z])) := by
            rw [hAs_take_step, hBs_take_step]
            exact perm_pool_step (As.take k) (Bs.take k) [z] a b
          rcases List.mem_cons.mp hrc with rfl | hrcR'
          · rcases hRprop (r₀, C₀) hrc₀ with ⟨_, hC₀len, hC₀sum, W₀, hW₀⟩
            dsimp only at hC₀len hC₀sum
            rw [hr₀_eq] at hC₀sum
            refine ⟨Nat.mod_lt _ hp0, by simp [hC₀len], ?_, a :: W₀, ?_⟩
            · simp only [List.map_cons, List.sum_cons, new_r, db]
              rw [Nat.add_mod (w b) (C₀.map w).sum p, hC₀sum, Nat.add_comm]
            · have hperm1 : (a :: b :: (As.take k ++ Bs.take k ++ [z])).Perm
                  (a :: b :: (C₀ ++ W₀)) :=
                List.Perm.cons a (List.Perm.cons b hW₀)
              have hperm2 : (a :: b :: (C₀ ++ W₀)).Perm ((b :: C₀) ++ (a :: W₀)) := by
                have hs : (a :: b :: (C₀ ++ W₀)).Perm (b :: a :: (C₀ ++ W₀)) := List.Perm.swap _ _ _
                have hm : (a :: (C₀ ++ W₀)).Perm (C₀ ++ (a :: W₀)) := List.perm_middle.symm
                exact hs.trans (List.Perm.cons b hm)
              exact (hpool.trans hperm1).trans hperm2
          · rcases List.mem_map.mp hrcR' with ⟨⟨r₁, C₁⟩, hrc₁, rfl⟩
            rcases hRprop (r₁, C₁) hrc₁ with ⟨_, hC₁len, hC₁sum, W₁, hW₁⟩
            dsimp only at hC₁len hC₁sum
            refine ⟨Nat.mod_lt _ hp0, by simp [hC₁len], ?_, b :: W₁, ?_⟩
            · simp only [List.map_cons, List.sum_cons, da]
              rw [Nat.add_mod (w a) (C₁.map w).sum p, hC₁sum, Nat.add_comm]
            · have hperm1 : (a :: b :: (As.take k ++ Bs.take k ++ [z])).Perm
                  (a :: b :: (C₁ ++ W₁)) :=
                List.Perm.cons a (List.Perm.cons b hW₁)
              have hperm2 : (a :: b :: (C₁ ++ W₁)).Perm ((a :: C₁) ++ (b :: W₁)) := by
                have hm : (b :: (C₁ ++ W₁)).Perm (C₁ ++ (b :: W₁)) := List.perm_middle.symm
                exact List.Perm.cons a hm
              exact (hpool.trans hperm1).trans hperm2
    rcases hbuild (p - 1) (Nat.le_refl _) with ⟨R, hRnd, hRlen, hRprop⟩
    have h0mem : 0 ∈ R.map Prod.fst :=
      mem_of_nodup_length_eq_bound hRnd
        (fun r hr => by
          rcases List.mem_map.mp hr with ⟨rc, hrc, rfl⟩
          exact (hRprop rc hrc).1)
        (by rw [List.length_map, hRlen]; omega) 0 hp0
    rcases List.mem_map.mp h0mem with ⟨⟨rZ, Z⟩, hZmem, hrZ0⟩
    dsimp only at hrZ0
    subst hrZ0
    rcases hRprop (0, Z) hZmem with ⟨_, hZlen, hZsum, W', hW'⟩
    dsimp only at hZlen hZsum
    have hAs_take : As.take (p - 1) = As := take_eq_self_of_le As (p - 1) (by omega)
    have hBs_take : Bs.take (p - 1) = Bs := take_eq_self_of_le Bs (p - 1) (by omega)
    rw [hAs_take, hBs_take, ← hP_decomp] at hW'
    exact ⟨Z, W', hW', by omega, hZsum⟩

private theorem egz_prime {α : Type} (p : Nat) (hp : IsPrime p)
    (w : α → Nat) (L : List α) (hL : L.length ≥ 2 * p - 1) :
    ∃ Z W : List α, L.Perm (Z ++ W) ∧ Z.length = p ∧ (Z.map w).sum % p = 0 := by
  have hp2 : p ≥ 2 := hp.1
  let L0 := L.take (2 * p - 1)
  let tail := L.drop (2 * p - 1)
  have hsplitL : L.Perm (L0 ++ tail) := by
    rw [List.take_append_drop]
  let P := isort (fun x => w x % p) L0
  have hPL0 : P.Perm L0 := isort_perm _ _
  have hPlen : P.length = 2 * p - 1 := by
    rw [hPL0.length_eq]
    simp [L0]
    omega
  have hPsorted : P.Pairwise (fun a b => w a % p ≤ w b % p) := isort_pairwise _ _
  have hLP : L.Perm (P ++ tail) := hsplitL.trans (hPL0.symm.append_right tail)
  rcases egz_prime_sorted p hp w P hPlen hPsorted with ⟨Z, W', hPW, hZlen, hZsum⟩
  refine ⟨Z, W' ++ tail, ?_, hZlen, hZsum⟩
  have h1 : (P ++ tail).Perm ((Z ++ W') ++ tail) := hPW.append_right tail
  rw [List.append_assoc] at h1
  exact hLP.trans h1

/-! ### Multiplicative composition and general EGZ -/

private theorem extract_blocks {α : Type} (a : Nat) (ha : a ≥ 1) (w : α → Nat)
    (hegz : ∀ (L : List α), L.length ≥ 2 * a - 1 →
      ∃ Z W : List α, L.Perm (Z ++ W) ∧ Z.length = a ∧ (Z.map w).sum % a = 0) :
    ∀ (t : Nat) (L : List α), L.length ≥ a * t + (a - 1) →
      ∃ (Bs : List (List α)) (R : List α),
        L.Perm (Bs.flatten ++ R) ∧
        Bs.length = t ∧
        ∀ B ∈ Bs, B.length = a ∧ (B.map w).sum % a = 0 := by
  intro t
  induction t with
  | zero =>
    intro L _
    exact ⟨[], L, List.Perm.refl _, rfl, fun _ h => absurd h (List.not_mem_nil _)⟩
  | succ t ih =>
    intro L hL
    have hL_ge : L.length ≥ 2 * a - 1 := by
      have hmul : a * (t + 1) = a * t + a := by rw [Nat.mul_add, Nat.mul_one]
      rw [hmul] at hL
      omega
    rcases hegz L hL_ge with ⟨Z, W, hperm, hZlen, hZsum⟩
    have hWlen : W.length ≥ a * t + (a - 1) := by
      have hlen_eq : L.length = Z.length + W.length := by
        rw [hperm.length_eq, List.length_append]
      rw [hZlen] at hlen_eq
      rw [Nat.mul_add, Nat.mul_one] at hL
      omega
    rcases ih W hWlen with ⟨Bs, R, hWperm, hBslen, hBsprop⟩
    refine ⟨Z :: Bs, R, ?_, by simp [hBslen], ?_⟩
    · simp only [List.flatten_cons, List.append_assoc]
      exact hperm.trans (hWperm.append_left Z)
    · intro B hB
      rcases List.mem_cons.mp hB with rfl | hBBs
      · exact ⟨hZlen, hZsum⟩
      · exact hBsprop B hBBs

private theorem egz_mul {α : Type} (a b : Nat) (ha : a ≥ 1) (hb : b ≥ 1) (w : α → Nat)
    (hegzA : ∀ (u : α → Nat) (L : List α), L.length ≥ 2 * a - 1 →
      ∃ Z W : List α, L.Perm (Z ++ W) ∧ Z.length = a ∧ (Z.map u).sum % a = 0)
    (hegzB : ∀ (u : List α → Nat) (L : List (List α)), L.length ≥ 2 * b - 1 →
      ∃ Z W : List (List α), L.Perm (Z ++ W) ∧ Z.length = b ∧ (Z.map u).sum % b = 0)
    (L : List α) (hL : L.length ≥ 2 * (a * b) - 1) :
    ∃ Z W : List α, L.Perm (Z ++ W) ∧ Z.length = a * b ∧ (Z.map w).sum % (a * b) = 0 := by
  have hL_blocks : L.length ≥ a * (2 * b - 1) + (a - 1) := by
    have h2b : 2 * b = (2 * b - 1) + 1 := by omega
    have hmul : a * (2 * b) = a * (2 * b - 1) + a := by
      calc
        a * (2 * b) = a * ((2 * b - 1) + 1) := congrArg (a * ·) h2b
        _ = a * (2 * b - 1) + a * 1 := Nat.mul_add a (2 * b - 1) 1
        _ = a * (2 * b - 1) + a := by rw [Nat.mul_one]
    have h2ab : 2 * (a * b) = a * (2 * b) := by rw [Nat.mul_left_comm]
    omega
  rcases extract_blocks a ha w (hegzA w) (2 * b - 1) L hL_blocks with
    ⟨Bs, R, hperm1, hBslen, hBsprop⟩
  let wb : List α → Nat := fun B => (B.map w).sum / a
  rcases hegzB wb Bs (by omega) with ⟨C, D, hCDperm, hClen, hCsum⟩
  let Z := C.flatten
  let W := D.flatten ++ R
  refine ⟨Z, W, ?_, ?_, ?_⟩
  · have hflat : Bs.flatten.Perm (C.flatten ++ D.flatten) := by
      have hf := perm_flatten_of_perm hCDperm
      simpa [List.flatten_append] using hf
    have h2 : (Bs.flatten ++ R).Perm ((C.flatten ++ D.flatten) ++ R) :=
      hflat.append_right R
    rw [List.append_assoc] at h2
    exact hperm1.trans h2
  · have hlenC : C.flatten.length = a * b := by
      have : ∀ (Xs : List (List α)), (∀ B ∈ Xs, B.length = a) →
          Xs.flatten.length = a * Xs.length := by
        intro Xs hXs
        induction Xs with
        | nil => simp
        | cons X Xs ih =>
          rw [List.flatten_cons, List.length_append, List.length_cons]
          have hX := hXs X (List.mem_cons_self _ _)
          have hrest := ih (fun B hB => hXs B (List.mem_cons_of_mem _ hB))
          rw [hX, hrest, Nat.mul_add, Nat.mul_one, Nat.add_comm]
      rw [this C (fun B hB => (hBsprop B (hCDperm.mem_iff.mpr (List.mem_append_left D hB))).1), hClen]
    exact hlenC
  · have hsum_eq : (C.flatten.map w).sum = a * (C.map wb).sum := by
      have hgen : ∀ (Xs : List (List α)), (∀ B ∈ Xs, (B.map w).sum % a = 0) →
          (Xs.flatten.map w).sum = a * (Xs.map wb).sum := by
        intro Xs hXs
        induction Xs with
        | nil => simp
        | cons X Xs ih =>
          rw [List.flatten_cons, List.map_append, sum_append_eq,
              List.map_cons, List.sum_cons, Nat.mul_add]
          have hX : (X.map w).sum % a = 0 := hXs X (List.mem_cons_self _ _)
          have hdivX : a * wb X = (X.map w).sum := by
            dsimp [wb]
            have := Nat.div_add_mod (X.map w).sum a
            rw [hX, Nat.add_zero] at this
            exact this
          have hrest := ih (fun B hB => hXs B (List.mem_cons_of_mem _ hB))
          rw [hdivX, hrest]
      exact hgen C (fun B hB => (hBsprop B (hCDperm.mem_iff.mpr (List.mem_append_left D hB))).2)
    rw [hsum_eq]
    have hdvd_b : b ∣ (C.map wb).sum := Nat.dvd_of_mod_eq_zero hCsum
    rcases hdvd_b with ⟨q, hq⟩
    rw [hq, ← Nat.mul_assoc]
    exact Nat.mul_mod_right (a * b) q

/-- Weighted Erdős–Ginzburg–Ziv Theorem for every modulus `m ≥ 1`. -/
theorem egz_weighted : ∀ (m : Nat), m ≥ 1 →
    ∀ {α : Type} (w : α → Nat) (L : List α), L.length ≥ 2 * m - 1 →
      ∃ Z W : List α, L.Perm (Z ++ W) ∧ Z.length = m ∧ (Z.map w).sum % m = 0 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm α w L hL
    by_cases hm1 : m = 1
    · subst hm1
      cases L with
      | nil => simp at hL
      | cons x xs =>
        exact ⟨[x], xs, List.Perm.refl _, rfl, by simp [Nat.mod_one]⟩
    · have hm2 : m ≥ 2 := by omega
      by_cases hprime : IsPrime m
      · exact egz_prime m hprime w L hL
      · have hex : ∃ d : Nat, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
          exact Classical.byContradiction fun hno =>
            hprime ⟨hm2, fun d hd =>
              Classical.byContradiction fun hnot =>
                hno ⟨d, hd, fun h1 => hnot (Or.inl h1), fun hm' => hnot (Or.inr hm')⟩⟩
        rcases hex with ⟨d, hd_dvd, hd1, hdm⟩
        rcases hd_dvd with ⟨q, hq⟩
        have hd_pos : 0 < d := by
          rcases Nat.eq_zero_or_pos d with rfl | hpos
          · simp at hq; omega
          · exact hpos
        have hd2 : d ≥ 2 := by omega
        have hq2 : q ≥ 2 := by
          rcases (by omega : q = 0 ∨ q = 1 ∨ q ≥ 2) with rfl | rfl | hq2
          · simp at hq; omega
          · simp at hq; omega
          · exact hq2
        have hd_lt : d < m := by
          have : d * 2 ≤ d * q := Nat.mul_le_mul_left d hq2
          omega
        have hq_lt : q < m := by
          have : 2 * q ≤ d * q := Nat.mul_le_mul_right q hd2
          omega
        subst hq
        exact egz_mul d q (by omega) (by omega) w
          (fun u L' hL' => ih d hd_lt (by omega) u L' hL')
          (fun u L' hL' => ih q hq_lt (by omega) u L' hL')
          L hL

/-- Unweighted Erdős–Ginzburg–Ziv Theorem for `List Nat`. -/
theorem egz (m : Nat) (hm : m ≥ 1) (L : List Nat) (hL : L.length ≥ 2 * m - 1) :
    ∃ Z W : List Nat, L.Perm (Z ++ W) ∧ Z.length = m ∧ Z.sum % m = 0 := by
  rcases egz_weighted m hm id L hL with ⟨Z, W, hperm, hlen, hsum⟩
  rw [List.map_id] at hsum
  exact ⟨Z, W, hperm, hlen, hsum⟩

end ModularWeakSchur
