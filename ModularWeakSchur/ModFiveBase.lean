import ModularWeakSchur.MultiColor

namespace ModularWeakSchur

private def countFive (A : List Nat) (r : Nat) : Nat :=
  A.countP (fun x => decide (x % 5 = r))

private theorem sumFiveCounts (A : List Nat) :
    countFive A 0 + countFive A 1 + countFive A 2 + countFive A 3 + countFive A 4 =
      A.length := by
  have h := sum_filter_range_fin 5 (fun x => (⟨x % 5, by omega⟩ : Fin 5)) A
  simp [List.range_succ, List.map_append, sum_append_eq, length_filter_eq_countP, countFive] at h
  unfold countFive
  omega

private theorem weightedFiveCounts (A : List Nat) :
    A.sum % 5 =
      (countFive A 1 + 2 * countFive A 2 + 3 * countFive A 3 + 4 * countFive A 4) % 5 := by
  have h := sum_mod_eq_weighted_range 5 (by omega) A
  simp [List.range_succ, List.map_append, sum_append_eq, countFive] at h
  simpa [countFive, Nat.add_assoc] using h

/-- At one more point than the number of summands, the omitted right-hand point
is the only choice outside the summands. -/
theorem modFive_omit_one_wsf {q : Nat} {A : List Nat} (hnd : A.Nodup)
    (hlen : A.length = 5 * q + 2)
    (havoid : ∀ y ∈ A, (2 * y) % 5 ≠ A.sum % 5) :
    IsWeaklySumFree 5 (5 * q + 1) A := by
  intro ⟨X, y, hX, hndX, hsub, hsum⟩
  have hlenX : (y :: X).length = A.length := by simp; omega
  have hall : ∀ a ∈ A, a ∈ y :: X := by
    intro a ha
    apply Classical.byContradiction
    intro hn
    have hnd' : (a :: y :: X).Nodup := List.nodup_cons.mpr ⟨hn, hndX⟩
    have hb := nodup_length_le_of_subset hnd' (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ha
      · exact hsub z hz)
    simp at hb
    omega
  have hp := perm_of_nodup_mutual hndX hnd hsub hall
  have ht := perm_sum_eq hp
  simp only [List.sum_cons] at ht
  exact havoid y (hsub y (by simp)) (by omega)

theorem ws5_lower_one (q : Nat) :
    HasValidColoring 5 1 (5*q+1) (5*q+1) := by
  refine ⟨fun _ => 0, ?_⟩
  intro _ ⟨X, y, hX, hnd, hsub, _⟩
  have h := nodup_length_le_of_subset hnd
    (B := natRange1 (5*q+1)) (fun a ha =>
       mem_natRange1_iff.mpr ⟨(hsub a ha).1, (hsub a ha).2.1⟩)
  simp [natRange1_length, hX] at h
  omega

theorem ws5_upper_one (q : Nat) (hq : q ≥ 1) :
    ¬ HasValidColoring 5 1 (5*q+1) (5*q+2) := by
  intro ⟨χ,hχ⟩
  let A := natRange1 (5*q+2)
  have hc (r : Nat) (hr : r < 5) :
      countFive A r = q + (if 1 ≤ r ∧ r ≤ 2 then 1 else 0) := by
    change resCount (5*q+2) 5 r = _
    rw [resCount_formula _ _ _ (by omega) hr]
    have hdiv : (5*q+2)/5 = q := by omega
    have hmod : (5*q+2)%5 = 2 := by omega
    rw [hdiv,hmod]
  have hs : A.sum % 5 = 3 := by
    rw [weightedFiveCounts A, hc 1 (by decide), hc 2 (by decide),
      hc 3 (by decide), hc 4 (by decide)]
    simp
    omega
  have hy : 4 ∈ A := mem_natRange1_iff.mpr ⟨by omega, by omega⟩
  let X := A.erase 4
  have hL : X.length = 5*q+1 := by
    dsimp [X]
    rw [List.length_erase_of_mem hy]
    simp [A, natRange1_length]
  have hp : A.Perm (4 :: X) := List.perm_cons_erase hy
  have htot := perm_sum_eq hp
  simp only [List.sum_cons] at htot
  have hx : X.sum % 5 = 4 := by omega
  apply hχ (χ 4)
  refine ⟨X, 4, hL, nodup_of_perm hp (natRange1_nodup _), ?_, by simpa using hx⟩
  intro a ha
  have hb := mem_natRange1_iff.mp (hp.mem_iff.mpr ha)
  have he : χ a = χ 4 := by apply Fin.ext; have := (χ a).isLt; have := (χ 4).isLt; omega
  exact ⟨hb.1,hb.2,he⟩

private def twoSpec (q : Nat) (c : Fin 2) (r : Fin 5) : Nat :=
  if c.val = 0 then ([0, 0, 2*q, q+1, 2*q+1] : List Nat)[r.val]! else
    ([2*q, 2*q+1, 1, q, 0] : List Nat)[r.val]!

private theorem twoSpec_budget (q : Nat) (r : Fin 5) :
    ((List.range 2).map (fun i => if hi : i < 2 then twoSpec q ⟨i,hi⟩ r else 0)).sum =
      resCount (10*q+4) 5 r.val := by
  rw [resCount_formula _ _ _ (by omega) r.isLt]
  have hdiv : (10*q+4)/5 = 2*q := by omega
  have hmod : (10*q+4)%5 = 4 := by omega
  rw [hdiv,hmod]
  obtain ⟨r, hr⟩ := r
  have hc : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    simp [List.range_succ, List.map_append, sum_append_eq, twoSpec] <;> omega

theorem ws5_lower_two (q : Nat) :
    HasValidColoring 5 2 (5*q+1) (10*q+4) := by
  refine validColoring_of_residueSpec (by decide) (by decide) (twoSpec q) (twoSpec_budget q) ?_
  intro c _ hsol
  let A := (natRange1 (10*q+4)).filter
    (fun x => decide (packColor (by decide) (by decide) (twoSpec q) x = c))
  have hc (r : Nat) (hr : r < 5) : countFive A r = twoSpec q c ⟨r,hr⟩ :=
    packColor_class_countP (by decide) (by decide) (twoSpec q) (twoSpec_budget q) c ⟨r,hr⟩
  have hnd : A.Nodup := (natRange1_nodup _).filter _
  have hL := sumFiveCounts A
  have hS := weightedFiveCounts A
  rw [hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), hc 3 (by decide), hc 4 (by decide)] at hL
  rw [hc 1 (by decide), hc 2 (by decide), hc 3 (by decide), hc 4 (by decide)] at hS
  have hlen : A.length = 5*q+2 := by
    by_cases h : c.val = 0 <;> simp [twoSpec,h] at hL <;> omega
  have havoid : ∀ y ∈ A, (2*y)%5 ≠ A.sum % 5 := by
    intro y hy he
    by_cases h : c.val = 0
    · simp [twoSpec,h] at hS
      have hy1 : y % 5 = 1 := by omega
      have hz : countFive A 1 = 0 := by rw [hc 1 (by decide)]; simp [twoSpec,h]
      exact List.countP_eq_zero.mp hz y hy (by simp [hy1])
    · simp [twoSpec,h] at hS
      have hy4 : y % 5 = 4 := by omega
      have hz : countFive A 4 = 0 := by rw [hc 4 (by decide)]; simp [twoSpec,h]
      exact List.countP_eq_zero.mp hz y hy (by simp [hy4])
  apply modFive_omit_one_wsf hnd hlen havoid
  rcases hsol with ⟨X,y,hX,hndX,hsub,hs⟩
  refine ⟨X,y,hX,hndX,?_ ,hs⟩
  intro a ha
  obtain ⟨hpos,hle,hcol⟩ := hsub a ha
  exact List.mem_filter.mpr ⟨mem_natRange1_iff.mpr ⟨hpos,hle⟩, by simp [hcol]⟩

private theorem sum_map_shift (L : List Nat) (a : Nat) :
    (L.map (fun x => x+a)).sum = L.sum + L.length*a := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih,Nat.add_mul]; omega

/-- Translation invariance of the congruent problem allows concatenation on
disjoint labels. -/
theorem ws5_concat {k₁ k₂ n₁ n₂ q : Nat}
    (h₁ : HasValidColoring 5 k₁ (5*q+1) n₁)
    (h₂ : HasValidColoring 5 k₂ (5*q+1) n₂) :
    HasValidColoring 5 (k₁+k₂) (5*q+1) (n₁+n₂) := by
  obtain ⟨χ,hχ⟩ := h₁
  obtain ⟨ψ,hψ⟩ := h₂
  let C : Nat → Fin (k₁+k₂) := fun x =>
    if x ≤ n₁ then ⟨(χ x).val, by have := (χ x).isLt; omega⟩
    else ⟨k₁ + (ψ (x-n₁)).val, by have := (ψ (x-n₁)).isLt; omega⟩
  refine ⟨C,?_⟩
  intro c ⟨X,y,hX,hnd,hsub,hs⟩
  by_cases hc : c.val < k₁
  · apply hχ ⟨c.val,hc⟩
    refine ⟨X,y,hX,hnd,?_ ,hs⟩
    intro x hx
    obtain ⟨hpos,_,hcol⟩ := hsub x hx
    have he := congrArg Fin.val hcol
    by_cases hle : x ≤ n₁
    · have hval : (χ x).val = c.val := by simpa [C,hle] using he
      exact ⟨hpos,hle,Fin.ext hval⟩
    · simp [C,hle] at he
      omega
  · have right (x : Nat) (hx : x ∈ y :: X) :
        n₁ < x ∧ x ≤ n₁+n₂ ∧ (ψ (x-n₁)).val = c.val-k₁ := by
          obtain ⟨_,hbound,hcol⟩ := hsub x hx
          have he := congrArg Fin.val hcol
          by_cases hle : x ≤ n₁
          · simp [C,hle] at he
            have := (χ x).isLt
            omega
          · simp [C,hle] at he
            exact ⟨by omega,hbound,by omega⟩
    let f : Nat → Nat := fun x => x - n₁
    let Y := X.map f
    have hndY : (f y :: Y).Nodup := by
      change ((y :: X).map f).Nodup
      rw [List.Nodup,List.pairwise_map]
      exact hnd.imp_of_mem (by intro a b ha hb hne; have := (right a ha).1; have := (right b hb).1; dsimp [f]; omega)
    have hYn : Y.length = X.length := by simp [Y]
    have hx : Y.map (fun x => x+n₁) = X := by
      dsimp [Y]
      rw [List.map_map]
      calc
        _ = X.map id := by
          apply List.map_congr_left
          intro x hx
          have := (right x (by simp [hx])).1
          dsimp [f]
          omega
        _ = X := List.map_id X
    have hsum := congrArg List.sum hx
    rw [sum_map_shift,hYn,hX] at hsum
    have hn : n₁ * q * 5 + Y.sum + n₁ = X.sum := by
      rw [Nat.add_mul, Nat.one_mul] at hsum
      rw [show 5*q*n₁ = n₁*q*5 by ac_rfl] at hsum
      omega
    have hy := right y (by simp)
    have hmul : (n₁ * q * 5 + Y.sum + n₁) % 5 = (Y.sum+n₁)%5 := by
      rw [show n₁*q*5+Y.sum+n₁ = 5*(n₁*q)+(Y.sum+n₁) by ac_rfl]
      exact Nat.mul_add_mod _ _ _
    have hc' : c.val-k₁ < k₂ := by have := c.isLt; omega
    apply hψ ⟨c.val-k₁,hc'⟩
    refine ⟨Y,f y,by omega,hndY,?_ ,?_⟩
    · intro a ha
      change a ∈ (y::X).map f at ha
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      obtain ⟨hpos,hle,hval⟩ := right x hx
      exact ⟨by dsimp [f]; omega,by dsimp [f]; omega,Fin.ext hval⟩
    · dsimp [f]
      rw [← hn,hmul] at hs
      omega

theorem ws5_exact_one (q : Nat) (hq : q ≥ 1) :
    IsModularWeakSchur 5 1 (5*q+1) (5*q+1) :=
  ⟨ws5_lower_one q, ws5_upper_one q hq⟩

private theorem colorClassFive_bound {q n k : Nat} (hq : q ≥ 1)
    (χ : Nat → Fin k) (hχ : ValidColoring 5 k (5*q+1) n χ) (c : Fin k) :
    let A := (natRange1 n).filter (fun x => decide ((χ x).val = c.val))
    A.Nodup ∧ IsWeaklySumFree 5 (5*q+1) A ∧ A.length ≤ 5*q+3 := by
  dsimp only
  let A := (natRange1 n).filter (fun x => decide ((χ x).val = c.val))
  have hnd : A.Nodup := (natRange1_nodup _).filter _
  have hfree : IsWeaklySumFree 5 (5*q+1) A := by
    intro hs
    apply hχ c
    apply hasWeakSchurSol_of_pred_list _ hs
    intro x hx
    obtain ⟨hI,hC⟩ := List.mem_filter.mp hx
    have hr := mem_natRange1_iff.mp hI
    exact ⟨hr.1,hr.2,Fin.ext (of_decide_eq_true hC)⟩
  refine ⟨hnd,hfree,?_⟩
  apply Classical.byContradiction
  intro hbad
  change ¬ A.length ≤ 5*q+3 at hbad
  apply hfree
  have hh : A.length ≥ extremalSize 5 (q*5+1) + 1 := by
    change A.length ≥ q*5+1+2+1
    omega
  have he := extremal_upper 5 q (by decide) hq A hnd hh
  simpa [Nat.mul_comm] using he

/-- The two-color obstruction reduces to the two-endpoint bound for one
extremal color in the two-color interval. -/
theorem ws5_upper_two_of_support (q : Nat) (hq : q ≥ 1)
    (hprofile : ∀ A : List Nat, A.Nodup → A.length = 5*q+3 →
      IsWeaklySumFree 5 (5*q+1) A →
      ∃ (a b : Nat), a < 5 ∧ b < 5 ∧
        A.length ≤ A.countP (fun x => decide (x%5=a)) +
          A.countP (fun x => decide (x%5=b)) + 1) :
    ¬ HasValidColoring 5 2 (5*q+1) (10*q+5) := by
  intro ⟨χ,hχ⟩
  let I := natRange1 (10*q+5)
  let A (c : Fin 2) := I.filter (fun x => decide ((χ x).val = c.val))
  have hsum : (A 0).length + (A 1).length = 10*q+5 := by
    have h := sum_filter_range_fin 2 χ I
    simpa [A,I,List.range_succ,List.map_append,sum_append_eq,natRange1_length] using h
  have hb0 := (colorClassFive_bound hq χ hχ 0).2.2
  have hb1 := (colorClassFive_bound hq χ hχ 1).2.2
  change (A 0).length ≤ 5*q+3 at hb0
  change (A 1).length ≤ 5*q+3 at hb1
  have he : ∃ c : Fin 2, (A c).length = 5*q+3 := by
    by_cases h : (A 0).length = 5*q+3
    · exact ⟨0,h⟩
    · exact ⟨1,by omega⟩
  obtain ⟨c,hc⟩ := he
  have hp := colorClassFive_bound hq χ hχ c
  obtain ⟨a,b,ha,hb,hsize⟩ := hprofile (A c) hp.1 hc hp.2.1
  have hcap (r : Nat) (hr : r < 5) : countFive (A c) r ≤ 2*q+1 := by
    let P : Nat → Bool := fun x => decide (x%5=r)
    have hnd : ((A c).filter P).Nodup := hp.1.filter _
    have hsub : ∀ x ∈ (A c).filter P, x ∈ I.filter P := by
      intro x hx
      obtain ⟨hxa,hxp⟩ := List.mem_filter.mp hx
      exact List.mem_filter.mpr ⟨(List.mem_filter.mp hxa).1,hxp⟩
    have hle := nodup_length_le_of_subset hnd hsub
    rw [length_filter_eq_countP,length_filter_eq_countP] at hle
    change countFive (A c) r ≤ resCount (10*q+5) 5 r at hle
    have hn : 10*q+5 = (2*q+1)*5 := by omega
    rw [hn, resCount_mul _ _ _ (by decide) hr] at hle
    exact hle
  have hca := hcap a ha
  have hcb := hcap b hb
  unfold countFive at hca hcb
  omega

/-- Five-color blocks and seed blocks at four, six, and seven colors fill
every color count from four onward. -/
theorem ws5_lower_ge_four_of_seeds (q : Nat) (hq : q ≥ 1)
    (h4 : HasValidColoring 5 4 (5*q+1) (4*(5*q+3)))
    (h6 : HasValidColoring 5 6 (5*q+1) (6*(5*q+3)))
    (h7 : HasValidColoring 5 7 (5*q+1) (7*(5*q+3)))
    (k : Nat) (hk : k ≥ 4) :
    HasValidColoring 5 k (5*q+1) (k*(5*q+3)) := by
  have h5 : HasValidColoring 5 5 (5*q+1) (5*(5*q+3)) := by
    have h := (ws_exact_dvd 5 q 1 (by decide) hq (by decide)).1
    simpa [extremalSize,extremalExcess,Nat.mul_comm,Nat.add_assoc] using h
  have h8 : HasValidColoring 5 8 (5*q+1) (8*(5*q+3)) := by
    have h := ws5_concat h4 h4
    have e : 4*(5*q+3) + 4*(5*q+3) = 8*(5*q+3) := by omega
    rw [e] at h
    exact h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hist : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k ≥ 9 := by omega
    rcases hist with rfl | rfl | rfl | rfl | rfl | hk'
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · have hsmall := ih (k-5) (by omega) (by omega)
      have h := ws5_concat hsmall h5
      have hkk : k - 5 + 5 = k := by omega
      have he : (k-5)*(5*q+3)+5*(5*q+3)=k*(5*q+3) := by
        rw [← Nat.add_mul, hkk]
      rw [hkk,he] at h
      exact h

end ModularWeakSchur
