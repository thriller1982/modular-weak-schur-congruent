import ModularWeakSchur.MultiColor
import ModularWeakSchur.PeriodicityBridge
import ModularWeakSchur.PeriodicityTransport

/-!
# Residue invariants for the eventual-periodicity argument

The size excess of a color class is the size of the complement of the
addends. A bounded complement can be transferred between color classes using
only truncated residue counts and the total residue.
-/

namespace ModularWeakSchur

private theorem partitionComplement
    {A B : List Nat} (hA : A.Nodup) (hB : B.Nodup) (hAB : ∀ a ∈ A, a ∈ B) :
    ∃ C : List Nat, (A ++ C).Perm B := by
  let C := B.filter (fun x => !decide (x ∈ A))
  have hC (a : Nat) : a ∈ C ↔ a ∈ B ∧ a ∉ A := by simp [C]
  have hnd : (A ++ C).Nodup := by
    refine nodup_append_iff.mpr ⟨hA, hB.filter _, ?_⟩
    exact fun a ha hc => (hC a).mp hc |>.2 ha
  refine ⟨C, perm_of_nodup_mutual hnd hB ?_ ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hAB a ha
    · exact (hC a).mp ha |>.1
  · intro a ha
    by_cases h : a ∈ A
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ ((hC a).mpr ⟨ha, h⟩)

/-- The weak solution is determined by the omitted elements, one of which
    is the distinguished result. The length equality avoids truncated
    subtraction when the class has at most as many elements as the addends. -/
theorem weakSchurSol_iff_complement {m l : Nat} {B : List Nat}
    (hm : 0 < m) (hB : B.Nodup) :
    HasWeakSchurSol m l B ↔
      ∃ (y : Nat) (Z : List Nat),
        (y :: Z).Nodup ∧ (∀ x ∈ y :: Z, x ∈ B) ∧
        l + (y :: Z).length = B.length ∧ (y + (y :: Z).sum) % m = B.sum % m := by
  constructor
  · intro ⟨X, y, hX, hnd, hsub, hmod⟩
    obtain ⟨Z, hperm⟩ := partitionComplement hnd hB hsub
    have hnd' := (hperm.nodup_iff).mpr hB
    rw [List.cons_append, List.nodup_cons, nodup_append_iff] at hnd'
    refine ⟨y, Z, List.nodup_cons.mpr ⟨fun hy => hnd'.1 (List.mem_append_right _ hy),
      hnd'.2.2.1⟩, ?_, ?_, ?_⟩
    · intro x hx
      apply hperm.mem_iff.mp
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_append_left _ (List.mem_cons_self _ _)
      · exact List.mem_append_right _ hx
    · have h := hperm.length_eq
      simp only [List.length_append, List.length_cons] at h ⊢
      omega
    · have h := perm_sum_eq hperm
      simp only [sum_append_eq, List.sum_cons] at h ⊢
      rw [← h]
      have hsum : y + X.sum + Z.sum = X.sum + (y + Z.sum) := by omega
      rw [hsum, Nat.add_mod X.sum (y + Z.sum) m, hmod, ← Nat.add_mod]
  · intro ⟨y, Z, hnd, hsub, hlen, hmod⟩
    obtain ⟨X, hperm⟩ := partitionComplement hnd hB hsub
    have hnd' := (hperm.nodup_iff).mpr hB
    rw [List.cons_append, List.nodup_cons, nodup_append_iff] at hnd'
    refine ⟨X, y, ?_, List.nodup_cons.mpr ⟨fun hy => hnd'.1 (List.mem_append_right _ hy),
      hnd'.2.2.1⟩, ?_, ?_⟩
    · have h := hperm.length_eq
      simp only [List.length_append, List.length_cons] at h hlen
      omega
    · intro x hx
      apply hperm.mem_iff.mp
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_append_left _ (List.mem_cons_self _ _)
      · exact List.mem_append_right _ hx
    · have h := perm_sum_eq hperm
      simp only [sum_append_eq, List.sum_cons] at h hmod
      rw [← h] at hmod
      have heq : y + (y + Z.sum) = (y + Z.sum) + y := by omega
      rw [heq] at hmod
      exact mod_cancel_left (y + Z.sum) X.sum y m hm hmod.symm

/-- Number of elements of one residue, retaining multiplicity. -/
def classResidueCount (m r : Nat) (A : List Nat) : Nat :=
  A.countP fun x => decide (x % m = r)

private theorem classResidueCount_cons (m r z : Nat) (Z : List Nat) :
    classResidueCount m r (z :: Z) =
      classResidueCount m r Z + (if z % m = r then 1 else 0) := by
  by_cases h : z % m = r <;> simp [classResidueCount, List.countP_cons, h]

private theorem classResidueCount_erase (m r : Nat) {B : List Nat} {b : Nat}
    (hb : b ∈ B) :
    classResidueCount m r B = classResidueCount m r (B.erase b) +
      (if b % m = r then 1 else 0) := by
  have h := (List.perm_cons_erase hb).countP_eq (fun x => decide (x % m = r))
  exact h.trans (classResidueCount_cons m r b (B.erase b))

private theorem exists_list_with_residues (m : Nat) (Z B : List Nat)
    (hB : B.Nodup)
    (hcap : ∀ r, classResidueCount m r Z ≤ classResidueCount m r B) :
    ∃ W : List Nat, W.Nodup ∧ (∀ x ∈ W, x ∈ B) ∧
      W.map (· % m) = Z.map (· % m) := by
  induction Z generalizing B with
  | nil => exact ⟨[], by simp, by simp, rfl⟩
  | cons z zs ih =>
      have hcapz := hcap (z % m)
      rw [classResidueCount_cons, if_pos rfl] at hcapz
      have hpos : 0 < classResidueCount m (z % m) B := by omega
      obtain ⟨b, hb, hmod⟩ := List.countP_pos_iff.mp hpos
      have hbz : b % m = z % m := of_decide_eq_true hmod
      have hcaps : ∀ r, classResidueCount m r zs ≤ classResidueCount m r (B.erase b) := by
        intro r
        have hcapr := hcap r
        rw [classResidueCount_cons, classResidueCount_erase m r hb, hbz] at hcapr
        omega
      obtain ⟨W, hW, hsub, hmap⟩ := ih (B.erase b) (hB.erase _) hcaps
      refine ⟨b :: W, List.nodup_cons.mpr ⟨fun h => hB.not_mem_erase (hsub b h), hW⟩,
        ?_, by simp [hbz, hmap]⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hb
      · exact List.mem_of_mem_erase (hsub x hx)

private theorem bounded_complement_transfers {m d : Nat} {A B Z : List Nat}
    (hB : B.Nodup) (hZ : Z.Nodup) (hsub : ∀ x ∈ Z, x ∈ A)
    (hz : Z.length ≤ d)
    (hc : ∀ r, min d (classResidueCount m r A) = min d (classResidueCount m r B)) :
    ∃ W : List Nat, W.Nodup ∧ (∀ x ∈ W, x ∈ B) ∧
      W.map (· % m) = Z.map (· % m) := by
  apply exists_list_with_residues m Z B hB
  intro r
  have hcount : classResidueCount m r Z ≤ d :=
    Nat.le_trans (List.countP_le_length _) hz
  have hmono : classResidueCount m r Z ≤ classResidueCount m r A := by
    rw [classResidueCount, classResidueCount, List.countP_eq_length_filter,
      List.countP_eq_length_filter]
    refine nodup_length_le_of_subset (hZ.filter _) ?_
    intro x hx
    rw [List.mem_filter] at hx ⊢
    exact ⟨hsub x hx.1, hx.2⟩
  have hmin : classResidueCount m r Z ≤ min d (classResidueCount m r A) := by
    omega
  rw [hc] at hmin
  omega

/-- Equal bounded residue counts and equal total residues preserve the existence
of a weak Schur solution when the two classes have equal bounded size excess. -/
theorem weakSchurSol_iff_of_truncated_counts {m l l' d : Nat} {A B : List Nat}
    (hm : 0 < m) (hA : A.Nodup) (hB : B.Nodup)
    (hsize : A.length + l' = B.length + l) (hsmall : A.length ≤ l + d)
    (hcounts : ∀ r, min d (classResidueCount m r A) = min d (classResidueCount m r B))
    (hsums : A.sum % m = B.sum % m) :
    HasWeakSchurSol m l A ↔ HasWeakSchurSol m l' B := by
  have transfer {s t : Nat} {U V : List Nat} (hU : U.Nodup) (hV : V.Nodup)
      (hsizes : U.length + t = V.length + s) (hbound : U.length ≤ s + d)
      (hcnt : ∀ r, min d (classResidueCount m r U) = min d (classResidueCount m r V))
      (hsum : U.sum % m = V.sum % m) :
      HasWeakSchurSol m s U → HasWeakSchurSol m t V := by
    intro hsol
    obtain ⟨y, Z, hyZ, hsub, hlen, hmod⟩ := (weakSchurSol_iff_complement hm hU).mp hsol
    obtain ⟨W, hW, hmem, hmap⟩ :=
      bounded_complement_transfers hV hyZ hsub (by omega) hcnt
    have hWlen : W.length = (y :: Z).length := by
      simpa using congrArg List.length hmap
    cases W with
    | nil => simp at hWlen
    | cons w T =>
        refine (weakSchurSol_iff_complement hm hV).mpr
          ⟨w, T, hW, hmem, by omega, ?_⟩
        have hhead : w % m = y % m := by
          simp only [List.map_cons, List.cons.injEq] at hmap
          exact hmap.1
        have hsum' : (w :: T).sum % m = (y :: Z).sum % m := by
          rw [sum_mod_eq_map_mod_sum (w :: T), hmap, ← sum_mod_eq_map_mod_sum]
        rw [Nat.add_mod w, hhead, hsum', ← Nat.add_mod, hmod, hsum]
  exact ⟨transfer hA hB hsize hsmall hcounts hsums,
    transfer hB hA hsize.symm (by omega) (fun r => (hcounts r).symm) hsums.symm⟩

/-- A trivial lower bound: successive blocks of length `l` use distinct colors. -/
theorem validColoring_blocks (m k l : Nat) (hk : 0 < k) (hl : 0 < l) :
    HasValidColoring m k l (k * l) := by
  let color : Nat → Fin k := fun x => ⟨((x - 1) / l) % k, Nat.mod_lt _ hk⟩
  refine ⟨color, ?_⟩
  intro c ⟨X, y, hlen, hnd, hsub, _⟩
  let F := (natRange1 l).map (fun i => i + c.val * l)
  have hF : F.length = l := by simp [F, natRange1_length]
  have hsubset : ∀ a ∈ y :: X, a ∈ F := by
    intro a ha
    obtain ⟨ha1, ha2, hcol⟩ := hsub a ha
    have hdivlt : (a - 1) / l < k := (Nat.div_lt_iff_lt_mul hl).mpr (by omega)
    have hdiv : (a - 1) / l = c.val := by
      have hh := congrArg Fin.val hcol
      simpa [color, Nat.mod_eq_of_lt hdivlt] using hh
    have hlo := (Nat.le_div_iff_mul_le hl).mp (Nat.le_of_eq hdiv.symm)
    have hup := (Nat.div_lt_iff_lt_mul hl).mp (show (a - 1) / l < c.val + 1 by omega)
    rw [Nat.add_mul, Nat.one_mul] at hup
    apply List.mem_map.mpr
    exact ⟨a - c.val * l, mem_natRange1_iff.mpr (by omega), by omega⟩
  have hh := nodup_length_le_of_subset hnd hsubset
  rw [hF, List.length_cons, hlen] at hh
  omega

theorem hasValidColoring_truncate {m k l n N : Nat} (h : n ≤ N)
    (hN : HasValidColoring m k l N) : HasValidColoring m k l n := by
  obtain ⟨χ, hχ⟩ := hN
  refine ⟨χ, fun c hsol => hχ c (hsol.mono ?_)⟩
  intro x hx
  exact ⟨hx.1, Nat.le_trans hx.2.1 h, hx.2.2⟩

private theorem greatestBeforeCut (P : Nat → Prop) (n b : Nat)
    (hnb : n < b) (h0 : P n) (hb : ¬ P b) :
    ∃ d, n ≤ d ∧ d < b ∧ P d ∧ ¬ P (d + 1) := by
  induction b generalizing n with
  | zero => omega
  | succ b ih =>
      by_cases h : P b
      · exact ⟨b, by omega, by omega, h, hb⟩
      · have hb' : n < b := by
          by_cases hne : n = b
          · exact (h (hne ▸ h0)).elim
          · omega
        obtain ⟨d, hl, hu, hd, hn⟩ := ih n hb' h0 h
        exact ⟨d, hl, by omega, hd, hn⟩

private theorem boundFamily (N : Nat) (P : Nat → Nat → Prop)
    (hP : ∀ x ≤ N, ∃ t, ∀ s ≥ t, P x s) :
    ∃ t, ∀ x ≤ N, ∀ s ≥ t, P x s := by
  induction N with
  | zero =>
      obtain ⟨t, h⟩ := hP 0 (Nat.le_refl _)
      refine ⟨t, fun x hx => ?_⟩
      have : x = 0 := by omega
      exact this ▸ h
  | succ N ih =>
      obtain ⟨t, ht⟩ := ih (fun x hx => hP x (by omega))
      obtain ⟨u, hu⟩ := hP (N + 1) (Nat.le_refl _)
      refine ⟨max t u, fun x hx s hs => ?_⟩
      by_cases h : x ≤ N
      · exact ht x h s (by omega)
      · have heq : x = N + 1 := by omega
        exact heq ▸ hu s (by omega)

/-- Reduces eventual periodicity to lifting each fixed bounded excess by
one period. This isolates the required forward-feasibility statement. -/
theorem eventual_exact_of_periodic_feasibility {m k : Nat} (hm : 2 ≤ m)
    (hk : 1 ≤ k)
    (hstable : ∀ d ≤ k * extremalExcess m, ∃ Q : Nat, ∀ q ≥ Q,
        HasValidColoring m k (q * m + 1) (k * (q * m + 1) + d) ↔
        HasValidColoring m k ((q + m) * m + 1) (k * ((q + m) * m + 1) + d)) :
    ∃ Q : Nat, ∀ q ≥ Q, ∃ d ≤ k * extremalExcess m,
      IsModularWeakSchur m k (q * m + 1) (k * (q * m + 1) + d) ∧
      IsModularWeakSchur m k ((q + m) * m + 1) (k * ((q + m) * m + 1) + d) := by
  obtain ⟨Q, hQ⟩ := boundFamily (k * extremalExcess m) _ hstable
  refine ⟨max 1 Q, fun q hq => ?_⟩
  let l := q * m + 1
  let l' := (q + m) * m + 1
  have hq1 : q ≥ 1 := by omega
  have hexpand (x : Nat) : k * extremalSize m x = k * x + k * extremalExcess m := by
    simp [extremalSize, Nat.mul_add]
  have htop : ¬ HasValidColoring m k l (k * l + k * extremalExcess m + 1) := by
    rw [← hexpand l]
    exact ws_upper_congruent m k q hm hk hq1
  obtain ⟨n, hnlo, hnhi, hYes, hNo⟩ := greatestBeforeCut
    (HasValidColoring m k l) (k * l) (k * l + k * extremalExcess m + 1)
    (by omega) (validColoring_blocks m k l hk (by dsimp [l]; omega)) htop
  let d := n - k * l
  have hn : n = k * l + d := by omega
  have hd : d ≤ k * extremalExcess m := by omega
  have hs : ∀ j ≤ k * extremalExcess m,
      HasValidColoring m k l (k * l + j) ↔ HasValidColoring m k l' (k * l' + j) := by
    exact fun j hj => hQ j hj q (by omega)
  refine ⟨d, hd, ⟨hn ▸ hYes, hn ▸ hNo⟩, (hs d hd).mp (hn ▸ hYes), ?_⟩
  by_cases hlast : d + 1 ≤ k * extremalExcess m
  · intro h
    apply hNo
    rw [hn, Nat.add_assoc]
    exact (hs (d + 1) hlast).mpr (by simpa [Nat.add_assoc] using h)
  · have hdeq : d = k * extremalExcess m := by omega
    rw [hdeq, ← hexpand l']
    exact ws_upper_congruent m k (q + m) hm hk (by omega)

private theorem sumMappedAdd {α : Type} (L : List α) (f g : α → Nat) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sumPointAbsent (L : List Nat) (r w : Nat) (h : r ∉ L) :
    (L.map (fun t => if r = t then w else 0)).sum = 0 := by
  induction L with
  | nil => simp
  | cons a t ih =>
      have hra : r ≠ a := fun e => h (e ▸ List.mem_cons_self _ _)
      have hr : r ∉ t := fun hx => h (List.mem_cons_of_mem _ hx)
      simp [hra, ih hr]

private theorem sumPoint (L : List Nat) (r w : Nat) (h : r ∈ L) (nd : L.Nodup) :
    (L.map (fun t => if r = t then w else 0)).sum = w := by
  induction L with
  | nil => simp at h
  | cons a t ih =>
      rw [List.nodup_cons] at nd
      rcases List.mem_cons.mp h with rfl | hr
      · simp [sumPointAbsent t r w nd.1]
      · have hra : r ≠ a := fun e => nd.1 (e ▸ hr)
        simp [hra, ih hr nd.2]

private theorem weightedResidueSum (m : Nat) (hm : 0 < m) (A : List Nat) :
    ((List.range m).map (fun r => r * classResidueCount m r A)).sum =
      (A.map (· % m)).sum := by
  induction A with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      have hzero (L : List Nat) : (L.map (fun r => r * classResidueCount m r [])).sum = 0 := by
        induction L with
        | nil => simp
        | cons a t ih => rw [List.map_cons, List.sum_cons, ih]; simp [classResidueCount]
      exact hzero _
  | cons a t ih =>
      have hmap :
          (List.range m).map (fun r => r * classResidueCount m r (a :: t)) =
            (List.range m).map
              (fun r => r * classResidueCount m r t + (if a % m = r then a % m else 0)) := by
        apply List.map_congr_left
        intro r _hr
        rw [classResidueCount_cons, Nat.mul_add]
        by_cases h : a % m = r
        · simp [h]
        · simp [h]
      rw [hmap, sumMappedAdd, ih, sumPoint _ _ _
        (List.mem_range.mpr (Nat.mod_lt _ hm)) (List.nodup_range m)]
      simp [Nat.add_comm]

private theorem sum_map_mod_transfer {α : Type} (L : List α) (f g : α → Nat) (m : Nat)
    (h : ∀ a ∈ L, f a % m = g a % m) :
    (L.map f).sum % m = (L.map g).sum % m := by
  induction L with
  | nil => simp
  | cons a t ih =>
      have htail : ∀ a ∈ t, f a % m = g a % m := fun a ha =>
        h a (List.mem_cons_of_mem _ ha)
      simp only [List.map_cons, List.sum_cons]
      rw [Nat.add_mod (f a), Nat.add_mod (g a), h a (List.mem_cons_self _ _), ih htail]

theorem totalResidue_of_counts_mod {m : Nat} {A B : List Nat}
    (hm : 0 < m) (h : ∀ r < m, classResidueCount m r A % m = classResidueCount m r B % m) :
    A.sum % m = B.sum % m := by
  rw [sum_mod_eq_map_mod_sum A, sum_mod_eq_map_mod_sum B,
    ← weightedResidueSum m hm A, ← weightedResidueSum m hm B]
  apply sum_map_mod_transfer
  intro r hr
  rw [Nat.mul_mod r (classResidueCount m r A), Nat.mul_mod r (classResidueCount m r B),
    h r (List.mem_range.mp hr)]

/-- The residue pattern of a class consists only of capped counts
and each count reduced modulo `m`. -/
theorem weakSchurSol_iff_of_residue_pattern {m l l' d : Nat} {A B : List Nat}
    (hm : 0 < m) (hA : A.Nodup) (hB : B.Nodup)
    (hsize : A.length + l' = B.length + l) (hsmall : A.length ≤ l + d)
    (hcounts : ∀ r < m, min d (classResidueCount m r A) = min d (classResidueCount m r B))
    (hmods : ∀ r < m, classResidueCount m r A % m = classResidueCount m r B % m) :
    HasWeakSchurSol m l A ↔ HasWeakSchurSol m l' B := by
  apply weakSchurSol_iff_of_truncated_counts hm hA hB hsize hsmall _ (totalResidue_of_counts_mod hm hmods)
  intro r
  by_cases hr : r < m
  · exact hcounts _ hr
  · have hnot (x : Nat) : x % m ≠ r := fun h => hr (h ▸ Nat.mod_lt x hm)
    have hzero (L : List Nat) : classResidueCount m r L = 0 := by
      induction L with
      | nil => rfl
      | cons a t ih => rw [classResidueCount_cons, ih, if_neg (hnot a)]
    rw [hzero A, hzero B]

/-- Sum over a finite coordinate set; its defining expression is the
one used by the residue-packing interface. -/
def periodicFinSum (n : Nat) (f : Fin n → Nat) : Nat :=
  ((List.range n).map (fun i => if hi : i < n then f ⟨i, hi⟩ else 0)).sum

private theorem periodicFinSum_add {n : Nat} (f g : Fin n → Nat) :
    periodicFinSum n (fun i => f i + g i) = periodicFinSum n f + periodicFinSum n g := by
  unfold periodicFinSum
  rw [← sumMappedAdd]
  congr 1
  apply List.map_congr_left
  intro i hi
  simp [List.mem_range.mp hi]

private theorem periodicFinSum_mul {n : Nat} (f : Fin n → Nat) (v : Nat) :
    periodicFinSum n (fun i => v * f i) = v * periodicFinSum n f := by
  unfold periodicFinSum
  have heq : ∀ L : List Nat,
      (L.map (fun i => if hi : i < n then v * f ⟨i, hi⟩ else 0)).sum =
        v * (L.map (fun i => if hi : i < n then f ⟨i, hi⟩ else 0)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons i t ih =>
        simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]
        by_cases hi : i < n <;> simp [hi]
  exact heq _

private theorem sumClassResidueCounts (m : Nat) (hm : 0 < m) (A : List Nat) :
    periodicFinSum m (fun r => classResidueCount m r.val A) = A.length := by
  unfold periodicFinSum
  have heq : (List.range m).map (fun i =>
        if hi : i < m then classResidueCount m i A else 0) =
      (List.range m).map (fun i => classResidueCount m i A) := by
    apply List.map_congr_left
    intro i hi
    simp [List.mem_range.mp hi]
  rw [heq]
  clear heq
  induction A with
  | nil =>
      have hzero (L : List Nat) : (L.map (fun r => classResidueCount m r [])).sum = 0 := by
        induction L with
        | nil => simp
        | cons a t ih => rw [List.map_cons, List.sum_cons, ih]; rfl
      exact hzero _
  | cons a t ih =>
      have hh : (fun r => classResidueCount m r (a :: t)) =
          (fun r => classResidueCount m r t + (if a % m = r then 1 else 0)) := by
        funext r
        exact classResidueCount_cons m r a t
      rw [hh, sumMappedAdd, ih, sumPoint _ _ _
        (List.mem_range.mpr (Nat.mod_lt _ hm)) (List.nodup_range m), List.length_cons]

private def periodicColorClass {k : Nat} (n : Nat) (χ : Nat → Fin k) (c : Fin k) :
    List Nat := (natRange1 n).filter (fun x => decide (χ x = c))

private theorem mem_periodicColorClass {k n x : Nat} {χ : Nat → Fin k} {c : Fin k} :
    x ∈ periodicColorClass n χ c ↔ 1 ≤ x ∧ x ≤ n ∧ χ x = c := by
  simp only [periodicColorClass, List.mem_filter, mem_natRange1_iff, decide_eq_true_eq]
  omega

private def periodicSpec {k : Nat} (m n : Nat) (χ : Nat → Fin k) :
    Fin k → Fin m → Nat :=
  fun i j => classResidueCount m j.val (periodicColorClass n χ i)

private theorem periodicSpec_columns {m k n : Nat} (χ : Nat → Fin k) (j : Fin m) :
    periodicFinSum k (fun i => periodicSpec m n χ i j) = resCount n m j.val := by
  unfold periodicFinSum resCount
  let L := (natRange1 n).filter (fun x => decide (x % m = j.val))
  have heq : (List.range k).map (fun i =>
      if hi : i < k then periodicSpec m n χ ⟨i, hi⟩ j else 0) =
    (List.range k).map (fun i => (L.filter (fun x => decide ((χ x).val = i))).length) := by
      apply List.map_congr_left
      intro i hi
      have hi' := List.mem_range.mp hi
      simp only [hi', ↓reduceDIte, periodicSpec, periodicColorClass, classResidueCount, L]
      rw [List.countP_eq_length_filter, List.filter_filter, List.filter_filter]
      congr 2
      funext a
      simp [Fin.ext_iff, Bool.and_comm]
  rw [heq, sum_filter_range_fin, length_filter_eq_countP]

private theorem resCount_add_period {n m v r : Nat} (hm : 1 ≤ m) (hr : r < m) :
    resCount (n + m * v) m r = resCount n m r + v := by
  rw [resCount_formula _ _ _ hm hr, resCount_formula _ _ _ hm hr,
    Nat.mul_comm m v, Nat.add_mul_div_right _ _ hm, Nat.add_mul_mod_self_right]
  omega

/-- If the saturated cells of one valid pattern support a slope matrix with
    margins `m` and `k`, this lifts the coloring by the required period. -/
theorem periodic_pump_of_slope {m k q d : Nat} {χ : Nat → Fin k}
    (hm : 2 ≤ m) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (hvalid : ValidColoring m k (q * m + 1) (k * (q * m + 1) + d) χ)
    (G : Fin k → Fin m → Nat)
    (hrows : ∀ i, periodicFinSum m (G i) = m)
    (hcols : ∀ j, periodicFinSum k (fun i => G i j) = k)
    (hsupp : ∀ i j,
      periodicSpec m (k * (q * m + 1) + d) χ i j < extremalExcess m → G i j = 0) :
    ∃ χ' : Nat → Fin k,
      ValidColoring m k ((q + m) * m + 1) (k * ((q + m) * m + 1) + d) χ' ∧
      ∀ i j, periodicSpec m (k * ((q + m) * m + 1) + d) χ' i j =
        periodicSpec m (k * (q * m + 1) + d) χ i j + m * G i j := by
  let l := q * m + 1
  let n := k * l + d
  let l' := (q + m) * m + 1
  let n' := k * l' + d
  let S := periodicSpec m n χ
  let T : Fin k → Fin m → Nat := fun i j => S i j + m * G i j
  have hm1 : 1 ≤ m := by omega
  have hl' : l' = l + m*m := by simp [l', l, Nat.add_mul, Nat.add_assoc, Nat.add_comm]
  have hn' : n' = n + m*(m*k) := by
    dsimp only [n', n]
    rw [hl', Nat.mul_add]
    simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, Nat.add_right_comm]
  have hc : ∀ j, periodicFinSum k (fun i => T i j) = resCount n' m j.val := by
    intro j
    rw [show (fun i => T i j) = (fun i => S i j + m * G i j) from rfl,
      periodicFinSum_add, periodicFinSum_mul, hcols, hn',
      resCount_add_period hm1 j.isLt]
    rw [show periodicFinSum k (fun i => S i j) = resCount n m j.val from
      periodicSpec_columns χ j]
  let χ' := packColor hm1 hk T
  refine ⟨χ', ?_, fun i j => packColor_class_countP hm1 hk T hc i j⟩
  intro c hsol
  let A := periodicColorClass n χ c
  let B := periodicColorClass n' χ' c
  have hdA : A.Nodup := (natRange1_nodup _).filter _
  have hdB : B.Nodup := (natRange1_nodup _).filter _
  have hno : IsWeaklySumFree m l A := by
    intro h
    apply hvalid c
    exact hasWeakSchurSol_of_pred_list (fun _ hx => mem_periodicColorClass.mp hx) h
  have hsizeA : A.length ≤ l + extremalExcess m := by
    by_cases h : A.length ≤ l + extremalExcess m
    · exact h
    · exact False.elim (hno (extremal_upper m q hm hq A hdA (by
        unfold extremalSize
        omega)))
  have hsA (j : Fin m) : classResidueCount m j.val A = S c j := rfl
  have hsB (j : Fin m) : classResidueCount m j.val B = T c j :=
    packColor_class_countP hm1 hk T hc c j
  have hlen : A.length + l' = B.length + l := by
    have hh : B.length = A.length + m*m := by
      rw [← sumClassResidueCounts m (by omega) B, ← sumClassResidueCounts m (by omega) A]
      simp only [hsA, hsB]
      rw [show (fun r => T c r) = (fun r => S c r + m * G c r) from rfl,
        periodicFinSum_add, periodicFinSum_mul, hrows]
    omega
  have hprofile := weakSchurSol_iff_of_residue_pattern (by omega : 0 < m) hdA hdB hlen hsizeA
  have hnot : ¬ HasWeakSchurSol m l' B := by
    apply mt _ hno
    apply Iff.mpr (hprofile ?_ ?_)
    · intro r hr
      let j : Fin m := ⟨r, hr⟩
      change min _ (classResidueCount m j.val A) = min _ (classResidueCount m j.val B)
      rw [hsA, hsB]
      change min _ (S c j) = min _ (S c j + m * G c j)
      by_cases h : S c j < extremalExcess m
      · have hz := hsupp c j h
        simp [hz]
      · omega
    · intro r hr
      let j : Fin m := ⟨r, hr⟩
      change classResidueCount m j.val A % m = classResidueCount m j.val B % m
      rw [hsA, hsB]
      change (S c j) % m = (S c j + m * G c j) % m
      rw [Nat.mul_comm m, Nat.add_mul_mod_self_right]
  obtain ⟨X, y, hx, hnd, hsub, hsum⟩ := hsol
  exact hnot ⟨X, y, hx, hnd, fun a ha => mem_periodicColorClass.mpr (hsub a ha), hsum⟩

private def UnboundedWitness {α : Type} (P : Nat → α → Prop) : Prop :=
  ∀ T, ∃ t ≥ T, ∃ x, P t x

private theorem fixedObserver {α : Type} (P : Nat → α → Prop)
    (F : Nat → α → Nat) (N : Nat)
    (hBound : ∀ t x, P t x → F t x ≤ N)
    (hP : UnboundedWitness P) :
    ∃ b ≤ N, UnboundedWitness (fun t x => P t x ∧ F t x = b) := by
  apply Classical.byContradiction
  intro hn
  have hh : ∀ b ≤ N, ∃ T, ∀ t ≥ T, ∀ x, ¬ (P t x ∧ F t x = b) := by
    intro b hb
    apply Classical.byContradiction
    intro h
    apply hn
    refine ⟨b, hb, ?_⟩
    intro T
    apply Classical.byContradiction
    intro hT
    exact h ⟨T, fun t ht x hx => hT ⟨t, ht, x, hx⟩⟩
  obtain ⟨T, hT⟩ := boundFamily N _ hh
  obtain ⟨t, ht, x, hx⟩ := hP T
  exact hT (F t x) (hBound t x hx) t ht x ⟨hx, rfl⟩

private theorem fixedObservers {α : Type} (L : List (Nat → α → Nat))
    (P : Nat → α → Prop) (N : Nat)
    (hBound : ∀ f ∈ L, ∀ t x, P t x → f t x ≤ N)
    (hP : UnboundedWitness P) :
    ∃ t₀ x₀, P t₀ x₀ ∧
      UnboundedWitness (fun t x => P t x ∧ ∀ f ∈ L, f t x = f t₀ x₀) := by
  induction L generalizing P with
  | nil =>
      obtain ⟨t, _, x, hx⟩ := hP 0
      exact ⟨t, x, hx, fun T => by
        obtain ⟨u, hu, y, hy⟩ := hP T
        exact ⟨u, hu, y, hy, by simp⟩⟩
  | cons f L ih =>
      obtain ⟨b, _hb, hF⟩ := fixedObserver P f N (hBound f (List.mem_cons_self _ _)) hP
      obtain ⟨t₀, x₀, hx₀, hL⟩ := ih (fun t x => P t x ∧ f t x = b)
        (fun g hg t x hx => hBound g (List.mem_cons_of_mem _ hg) t x hx.1) hF
      refine ⟨t₀, x₀, hx₀.1, fun T => ?_⟩
      obtain ⟨t, ht, x, hx, h₁⟩ := hL T
      refine ⟨t, ht, x, hx.1, fun g hg => ?_⟩
      rcases List.mem_cons.mp hg with rfl | hg
      · exact hx.2.trans hx₀.2.symm
      · exact h₁ g hg

private theorem finSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    periodicFinSum n f = periodicFinSum n g := by
  rw [funext h]

private theorem finSum_const (n v : Nat) :
    periodicFinSum n (fun _ => v) = n * v := by
  unfold periodicFinSum
  rw [← map_range_sum_eq_const_mul n v]
  congr 1
  apply List.map_congr_left
  intro i hi
  simp [List.mem_range.mp hi]

private theorem finSum_ge_single {n : Nat} (f : Fin n → Nat) (j : Fin n) :
    f j ≤ periodicFinSum n f := by
  have bound (L : List Nat) (h : j.val ∈ L) :
      f j ≤ (L.map (fun i => if hi : i < n then f ⟨i, hi⟩ else 0)).sum := by
    induction L with
    | nil => simp at h
    | cons a t ih =>
        rw [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp h with heq | hm
        · subst a
          simp [j.isLt]
        · have hh := ih hm
          omega
  exact bound _ (List.mem_range.mpr j.isLt)

private theorem sum_colorClass_length {k n : Nat} (χ : Nat → Fin k) :
    periodicFinSum k (fun i => (periodicColorClass n χ i).length) = n := by
  unfold periodicFinSum
  have hmap : (List.range k).map (fun i =>
      if hi : i < k then (periodicColorClass n χ ⟨i, hi⟩).length else 0) =
      (List.range k).map (fun i =>
        ((natRange1 n).filter (fun x => decide ((χ x).val = i))).length) := by
    apply List.map_congr_left
    intro i hi
    simp [List.mem_range.mp hi, periodicColorClass, Fin.ext_iff]
  rw [hmap, sum_filter_range_fin, natRange1_length]

private theorem deficit_bounded {m k q d : Nat} {χ : Nat → Fin k}
    (hm : 2 ≤ m) (hq : 1 ≤ q)
    (hvalid : ValidColoring m k (q * m + 1) (k * (q * m + 1) + d) χ) :
    let l := q * m + 1
    let n := k * l + d
    (∀ i, (periodicColorClass n χ i).length ≤ l + extremalExcess m) ∧
    (∀ i, l + extremalExcess m - (periodicColorClass n χ i).length ≤
      k * extremalExcess m) := by
  dsimp only
  let l := q * m + 1
  let n := k * l + d
  let E := extremalExcess m
  have hub (i : Fin k) : (periodicColorClass n χ i).length ≤ l + E := by
    apply Classical.byContradiction
    intro h
    apply hvalid i
    refine hasWeakSchurSol_of_pred_list (fun _ hx => mem_periodicColorClass.mp hx) ?_
    apply extremal_upper m q hm hq
    · exact (natRange1_nodup _).filter _
    · change (periodicColorClass n χ i).length ≥ l + E + 1
      omega
  refine ⟨hub, fun i => ?_⟩
  let F : Fin k → Nat := fun j => l + E - (periodicColorClass n χ j).length
  have hbal : periodicFinSum k (fun _ => l + E) = n + periodicFinSum k F := by
    rw [← sum_colorClass_length χ (n := n), ← periodicFinSum_add]
    apply finSum_congr
    intro j
    have hh := hub j
    dsimp [F]
    omega
  rw [finSum_const, Nat.mul_add] at hbal
  have hb := finSum_ge_single F i
  dsimp only [n] at hbal
  change F i ≤ k * E
  omega

private def finiteIndexes (n : Nat) : List (Fin n) :=
  (List.range n).filterMap (fun i => if h : i < n then some ⟨i, h⟩ else none)

private theorem mem_finiteIndexes {n : Nat} (i : Fin n) : i ∈ finiteIndexes n := by
  apply List.mem_filterMap.mpr
  exact ⟨i.val, List.mem_range.mpr i.isLt, by simp [i.isLt]⟩

private theorem fixedPeriodicPatterns {m k b d : Nat} (hm : 2 ≤ m)
    (P : Nat → (Nat → Fin k) → Prop)
    (hValid : ∀ t χ, P t χ →
      let q := (t+1)*m+b
      ValidColoring m k (q*m+1) (k*(q*m+1)+d) χ)
    (hP : UnboundedWitness P) :
    let l (t : Nat) := ((t+1)*m+b)*m+1
    let n (t : Nat) := k*l t+d
    let A (t : Nat) (χ : Nat → Fin k) := periodicSpec m (n t) χ
    ∃ t₀ χ₀, P t₀ χ₀ ∧ UnboundedWitness (fun t χ => P t χ ∧
      (∀ i, (periodicColorClass (n t) χ i).length + l t₀ =
        (periodicColorClass (n t₀) χ₀ i).length + l t) ∧
      (∀ i j, min (extremalExcess m) (A t χ i j) =
        min (extremalExcess m) (A t₀ χ₀ i j)) ∧
      (∀ i j, (A t χ i j) % m = (A t₀ χ₀ i j) % m)) := by
  dsimp only
  let l (t : Nat) := ((t+1)*m+b)*m+1
  let n (t : Nat) := k*l t + d
  let E := extremalExcess m
  let A (t : Nat) (χ : Nat → Fin k) := periodicSpec m (n t) χ
  let D (i : Fin k) (t : Nat) (χ : Nat → Fin k) :=
    l t + E - (periodicColorClass (n t) χ i).length
  let C (i : Fin k) (j : Fin m) (t : Nat) (χ : Nat → Fin k) := min E (A t χ i j)
  let R (i : Fin k) (j : Fin m) (t : Nat) (χ : Nat → Fin k) := (A t χ i j) % m
  let DK := (finiteIndexes k).map D
  let CR := (finiteIndexes k).flatMap (fun i =>
    (finiteIndexes m).flatMap (fun j => [C i j, R i j]))
  let L := DK ++ CR
  have hD (t : Nat) (χ : Nat → Fin k) (h : P t χ) :=
    deficit_bounded hm (by
      have hh := Nat.mul_le_mul_right m (show 1 ≤ t+1 by omega)
      rw [Nat.one_mul] at hh
      omega : 1 ≤ (t+1)*m+b) (hValid t χ h)
  have hBound : ∀ f ∈ L, ∀ t χ, P t χ → f t χ ≤ k*E + E + m := by
    intro f hf t χ h
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
      have hh := (hD t χ h).2 i
      change D i t χ ≤ k*E at hh
      omega
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hf
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hi
      have hc : f = C i j ∨ f = R i j := by simpa [eq_comm] using hj
      rcases hc with rfl | rfl
      · change min E (A t χ i j) ≤ _
        omega
      · change (A t χ i j) % m ≤ _
        have hh := Nat.mod_lt (A t χ i j) (by omega : 0 < m)
        omega
  obtain ⟨t₀, χ₀, h₀, hsame⟩ := fixedObservers L P (k*E + E + m) hBound hP
  refine ⟨t₀, χ₀, h₀, fun T => ?_⟩
  obtain ⟨t, ht, χ, h, hsame'⟩ := hsame T
  refine ⟨t, ht, χ, h, ?_, ?_, ?_⟩
  · intro i
    have hh := hsame' (D i) (List.mem_append_left _
      (List.mem_map.mpr ⟨i, mem_finiteIndexes i, rfl⟩))
    have hb := (hD t χ h).1 i
    have hb₀ := (hD t₀ χ₀ h₀).1 i
    change (periodicColorClass (n t) χ i).length ≤ l t + E at hb
    change (periodicColorClass (n t₀) χ₀ i).length ≤ l t₀ + E at hb₀
    change (periodicColorClass (n t) χ i).length + l t₀ =
      (periodicColorClass (n t₀) χ₀ i).length + l t
    dsimp only [D] at hh
    omega
  · intro i j
    exact hsame' (C i j) (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, mem_finiteIndexes i,
        List.mem_flatMap.mpr ⟨j, mem_finiteIndexes j, by simp⟩⟩))
  · intro i j
    exact hsame' (R i j) (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, mem_finiteIndexes i,
        List.mem_flatMap.mpr ⟨j, mem_finiteIndexes j, by simp⟩⟩))

/-- The nonnegative integral slope assertion for affine transportation margins. -/
def PeriodicSlopePrinciple (m k : Nat) : Prop :=
  ∀ (allowed : Fin k → Fin m → Prop) (r₀ : Fin k → Nat) (c₀ : Fin m → Nat),
    (∀ T, ∃ t ≥ T, ∃ z : Fin k → Fin m → Nat,
      (∀ i j, ¬ allowed i j → z i j = 0) ∧
      (∀ i, periodicFinSum m (z i) = r₀ i + m*t) ∧
      (∀ j, periodicFinSum k (fun i => z i j) = c₀ j + k*t)) →
    ∃ z : Fin k → Fin m → Nat,
      (∀ i j, ¬ allowed i j → z i j = 0) ∧
      (∀ i, periodicFinSum m (z i) = m) ∧
      (∀ j, periodicFinSum k (fun i => z i j) = k)

/-- Stabilization on any one residue progression, given the slope assertion. -/
theorem eventual_grid_feasibility_of_transport {m k : Nat}
    (hm : 2 ≤ m) (hk : 1 ≤ k) (transport : PeriodicSlopePrinciple m k)
    (b d : Nat) :
    let l (t : Nat) := ((t+1)*m+b)*m+1
    let n (t : Nat) := k*l t+d
    ∃ T : Nat, ∀ t ≥ T,
      HasValidColoring m k (l t) (n t) ↔ HasValidColoring m k (l (t+1)) (n (t+1)) := by
  dsimp only
  let q (t : Nat) := (t+1)*m+b
  let l (t : Nat) := q t*m+1
  let n (t : Nat) := k*l t+d
  let P (t : Nat) (χ : Nat → Fin k) := ValidColoring m k (l t) (n t) χ
  let E := extremalExcess m
  have hm0 : 0 < m := by omega
  have hq (t : Nat) : 1 ≤ q t := by
    have hh := Nat.mul_le_mul_right m (show 1 ≤ t+1 by omega)
    rw [Nat.one_mul] at hh
    dsimp [q]
    omega
  by_cases h : UnboundedWitness P
  · obtain ⟨t₀, χ₀, hp₀, hfamily⟩ :=
      fixedPeriodicPatterns (m := m) (k := k) (b := b) (d := d) hm P (fun _ _ hp => hp) h
    let S (t : Nat) (χ : Nat → Fin k) := periodicSpec m (n t) χ
    let C₀ := S t₀ χ₀
    let L (s : Nat) := if s < E then s else s % m
    let Z (s : Nat) := if s < E then 0 else s / m
    let B₀ (i : Fin k) (j : Fin m) := L (C₀ i j)
    let Z₀ (i : Fin k) (j : Fin m) := Z (C₀ i j)
    let allowed (i : Fin k) (j : Fin m) := E ≤ C₀ i j
    have hsplit (s : Nat) : L s + m * Z s = s := by
      by_cases sh : s < E
      · simp [L, Z, sh]
      · simp only [L, Z, sh, if_false]
        rw [Nat.add_comm]
        exact Nat.div_add_mod s m
    have hTransport : ∀ T, ∃ u ≥ T, ∃ z : Fin k → Fin m → Nat,
        (∀ i j, ¬ allowed i j → z i j = 0) ∧
        (∀ i, periodicFinSum m (z i) = periodicFinSum m (Z₀ i) + m*u) ∧
        (∀ j, periodicFinSum k (fun i => z i j) =
          periodicFinSum k (fun i => Z₀ i j) + k*u) := by
      intro T
      obtain ⟨t, ht, χ, _hp, hsize, hcap, hmod⟩ := hfamily (T + t₀)
      let u := t - t₀
      let C := S t χ
      let z (i : Fin k) (j : Fin m) := Z (C i j)
      have ht' : t = t₀ + u := by omega
      have hl' : l t = l t₀ + m*(m*u) := by
        rw [ht']
        simp [l, q, Nat.add_mul, Nat.mul_add, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm,
          Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      have hn' : n t = n t₀ + m*(m*k*u) := by
        dsimp only [n]
        rw [hl', Nat.mul_add]
        simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_right_comm]
      have hbase (i : Fin k) (j : Fin m) : L (C i j) = B₀ i j := by
        have hc := hcap i j
        have hmj := hmod i j
        change min E (C i j) = min E (C₀ i j) at hc
        change C i j % m = C₀ i j % m at hmj
        by_cases hlow : C₀ i j < E
        · have hs : C i j < E := by omega
          have he : C i j = C₀ i j := by omega
          simp [B₀, L, hs, hlow, he]
        · have hs : ¬ C i j < E := by omega
          simp [B₀, L, hs, hlow, hmj]
      have hb₀ (i : Fin k) (j : Fin m) : C₀ i j = B₀ i j + m*Z₀ i j :=
        (hsplit _).symm
      have hb (i : Fin k) (j : Fin m) : C i j = B₀ i j + m*z i j := by
        rw [← hbase i j]
        exact (hsplit _).symm
      refine ⟨u, by omega, z, ?_, ?_, ?_⟩
      · intro i j hnot
        have hc := hcap i j
        change min E (C i j) = min E (C₀ i j) at hc
        change ¬ E ≤ C₀ i j at hnot
        have hlow : C i j < E := by omega
        simp [z, Z, hlow]
      · intro i
        have hr := hsize i
        change (periodicColorClass (n t) χ i).length + l t₀ =
          (periodicColorClass (n t₀) χ₀ i).length + l t at hr
        rw [← sumClassResidueCounts m hm0 (periodicColorClass (n t) χ i),
          ← sumClassResidueCounts m hm0 (periodicColorClass (n t₀) χ₀ i)] at hr
        change periodicFinSum m (C i) + l t₀ =
          periodicFinSum m (C₀ i) + l t at hr
        rw [show C i = (fun j => B₀ i j + m*z i j) from funext (hb i),
          show C₀ i = (fun j => B₀ i j + m*Z₀ i j) from funext (hb₀ i),
          periodicFinSum_add, periodicFinSum_add, periodicFinSum_mul,
          periodicFinSum_mul, hl'] at hr
        apply Nat.eq_of_mul_eq_mul_left hm0
        rw [Nat.mul_add]
        omega
      · intro j
        have hcol := periodicSpec_columns (m := m) (n := n t) χ j
        have hcol₀ := periodicSpec_columns (m := m) (n := n t₀) χ₀ j
        have hres : resCount (n t) m j.val = resCount (n t₀) m j.val + m*k*u := by
          rw [hn', resCount_add_period (by omega) j.isLt]
        rw [hres, ← hcol₀] at hcol
        change periodicFinSum k (fun i => C i j) =
          periodicFinSum k (fun i => C₀ i j) + m*k*u at hcol
        rw [show (fun i => C i j) = (fun i => B₀ i j + m*z i j) from
            funext (fun i => hb i j),
          show (fun i => C₀ i j) = (fun i => B₀ i j + m*Z₀ i j) from
            funext (fun i => hb₀ i j),
          periodicFinSum_add, periodicFinSum_add, periodicFinSum_mul,
          periodicFinSum_mul, Nat.mul_assoc] at hcol
        apply Nat.eq_of_mul_eq_mul_left hm0
        rw [Nat.mul_add]
        omega
    obtain ⟨G, hG, hrows, hcols⟩ := transport allowed
      (fun i => periodicFinSum m (Z₀ i)) (fun j => periodicFinSum k (fun i => Z₀ i j))
      hTransport
    have forever (u : Nat) : ∃ χ, P (t₀+u) χ ∧
        ∀ i j, C₀ i j ≤ S (t₀+u) χ i j := by
      induction u with
      | zero => exact ⟨χ₀, hp₀, fun _ _ => Nat.le_refl _⟩
      | succ u ih =>
          obtain ⟨χ, hp, hmono⟩ := ih
          have hspec : ∀ i j, S (t₀+u) χ i j < E → G i j = 0 := by
            intro i j hh
            apply hG i j
            change ¬ E ≤ C₀ i j
            have hh' := hmono i j
            omega
          obtain ⟨χ', hp', hsp'⟩ := periodic_pump_of_slope hm hk (hq (t₀+u)) hp
            G hrows hcols hspec
          have hqstep : q (t₀+u+1) = q (t₀+u)+m := by
            simp [q, Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          refine ⟨χ', ?_, fun i j => ?_⟩
          · change ValidColoring m k (q (t₀+u+1)*m+1)
              (k*(q (t₀+u+1)*m+1)+d) χ'
            rw [hqstep]
            exact hp'
          · change C₀ i j ≤ periodicSpec m (k*(q (t₀+u+1)*m+1)+d) χ' i j
            rw [hqstep, hsp']
            have hh := hmono i j
            change C₀ i j ≤ periodicSpec m (k*(q (t₀+u)*m+1)+d) χ i j at hh
            omega
    have hfeas (t : Nat) (ht : t ≥ t₀) : HasValidColoring m k (l t) (n t) := by
      obtain ⟨χ, hχ, _⟩ := forever (t-t₀)
      rw [Nat.add_comm, Nat.sub_add_cancel ht] at hχ
      exact ⟨χ, hχ⟩
    exact ⟨t₀, fun t ht => ⟨fun _ => hfeas _ (by omega), fun _ => hfeas _ ht⟩⟩
  · have hnot : ∃ T, ∀ t ≥ T, ¬ HasValidColoring m k (l t) (n t) := by
      apply Classical.byContradiction
      intro no
      apply h
      intro T
      apply Classical.byContradiction
      intro tn
      exact no ⟨T, fun t ht ⟨χ, hχ⟩ => tn ⟨t, ht, χ, hχ⟩⟩
    obtain ⟨T, hn⟩ := hnot
    exact ⟨T, fun t ht => ⟨fun x => (hn t ht x).elim, fun x => (hn (t+1) (by omega) x).elim⟩⟩

/-- For every fixed `m ≥ 2` and `k ≥ 1`, the maximum excess above
    `k(qm+1)` is eventually unchanged by advancing `q` by `m`. -/
theorem ws_eventually_periodic (m k : Nat) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    ∃ Q : Nat, ∀ q ≥ Q, ∃ d ≤ k * extremalExcess m,
      IsModularWeakSchur m k (q * m + 1) (k * (q * m + 1) + d) ∧
      IsModularWeakSchur m k ((q + m) * m + 1) (k * ((q + m) * m + 1) + d) := by
  have hTransport : PeriodicSlopePrinciple m k := by
    intro allowed r₀ c₀ h
    exact transport_slope allowed r₀ c₀ h
  apply eventual_exact_of_periodic_feasibility hm hk
  apply periodicColoringResidueStep_to_shift m k (by omega)
  intro b _hb d _hd
  exact eventual_grid_feasibility_of_transport hm hk hTransport b d



/-- The degenerate modulus-one case has constant excess zero. -/
theorem ws_mod_one_exact (k l : Nat) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    IsModularWeakSchur 1 k l (k*l) := by
  refine ⟨validColoring_blocks 1 k l hk hl, ?_⟩
  intro ⟨χ,hχ⟩
  let I := natRange1 (k*l+1)
  let A (c : Nat) := I.filter (fun x => decide ((χ x).val = c))
  have hs : ((List.range k).map (fun c => (A c).length)).sum ≥
      (List.range k).length * l + 1 := by
    rw [List.length_range]
    have h : ((List.range k).map (fun c => (A c).length)).sum = k*l+1 := by
      simpa [A,I,natRange1_length] using sum_filter_range_fin k χ I
    rw [h]
    exact Nat.le_refl _
  obtain ⟨c,hc,hcap⟩ := pigeonhole_list_sum (List.range k) (fun c => (A c).length) l hs
  have hc' : c < k := List.mem_range.mp hc
  have hnd : (A c).Nodup := (natRange1_nodup _).filter _
  cases he : A c with
  | nil => simp [he] at hcap
  | cons y ys =>
    let X := ys.take l
    have hm : y :: X ⊆ A c := by
      intro z hz
      rw [he]
      rcases List.mem_cons.mp hz with rfl | hz
      · simp
      · exact List.mem_cons_of_mem _ ((List.take_sublist l ys).mem hz)
    have hndX : (y :: X).Nodup := by
      rw [he,List.nodup_cons] at hnd
      exact List.nodup_cons.mpr ⟨fun h => hnd.1 ((List.take_sublist l ys).mem h),hnd.2.sublist (List.take_sublist l ys)⟩
    apply hχ ⟨c,hc'⟩
    refine ⟨X,y,?_,hndX,?_,by simp [Nat.mod_one]⟩
    · simp [he] at hcap
      simp [X,Nat.min_eq_left (show l ≤ ys.length by omega)]
    · intro z hz
      obtain ⟨hI,hC⟩ := List.mem_filter.mp (hm hz)
      exact ⟨(mem_natRange1_iff.mp hI).1,(mem_natRange1_iff.mp hI).2,Fin.ext (of_decide_eq_true hC)⟩

/-- All positive moduli, with modulus one covered by its constant zero excess. -/
theorem ws_eventually_periodic_positive (m k : Nat) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∃ Q : Nat, ∀ q ≥ Q, ∃ d ≤ k * extremalExcess m,
      IsModularWeakSchur m k (q*m+1) (k*(q*m+1)+d) ∧
      IsModularWeakSchur m k ((q+m)*m+1) (k*((q+m)*m+1)+d) := by
  by_cases h : m=1
  · subst m
    refine ⟨0,fun q _ => ⟨0,by omega,?_⟩⟩
    simpa using And.intro (ws_mod_one_exact k (q+1) hk (by omega))
      (ws_mod_one_exact k (q+1+1) hk (by omega))
  · exact ws_eventually_periodic m k (by omega) hk

end ModularWeakSchur
