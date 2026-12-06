import ModularWeakSchur.MultiColor

/-!
# Integral transportation for a recurring affine family

A finite transportation relation using slot lists, then its use to recover a
constant integer matrix of slopes from unboundedly many feasible instances.
-/

namespace ModularWeakSchur

private def Subbag {α : Type} (A L : List α) : Prop := ∃ B, L.Perm (A ++ B)

private theorem sb_of_perm {α : Type} {A L M : List α} (h : Subbag A L)
    (hp : M.Perm L) : Subbag A M := by
  obtain ⟨B,hB⟩ := h
  exact ⟨B,hp.trans hB⟩

private theorem sb_len {α : Type} {A L : List α} (h : Subbag A L) :
    A.length ≤ L.length := by
  obtain ⟨B,hB⟩ := h
  have hh := hB.length_eq
  simp at hh
  omega

private theorem sb_mem {α : Type} {A L : List α} (h : Subbag A L)
    {x : α} (hx : x ∈ A) : x ∈ L := by
  obtain ⟨B,hB⟩ := h
  exact hB.mem_iff.mpr (List.mem_append_left _ hx)

private theorem sb_app {α : Type} {U A B : List α} (h : Subbag U A) :
    Subbag U (A++B) := by
  obtain ⟨W,hW⟩ := h
  exact ⟨W++B,by simpa only [List.append_assoc] using hW.append_right B⟩

private def neighbor {α β : Type} (e : α → β → Bool) (A : List α) (y : β) :=
  A.any (fun x => e x y)

private theorem neighbor_mono {α β : Type} (e : α → β → Bool) {A B : List α}
    (h : Subbag A B) (y : β) (hy : neighbor e A y = true) :
    neighbor e B y = true := by
  obtain ⟨x,hx,he⟩ := List.any_eq_true.mp hy
  exact List.any_eq_true.mpr ⟨x,sb_mem h hx,he⟩

private def Hall {α β : Type} (e : α → β → Bool) (L : List α) (R : List β) : Prop :=
  ∀ A, Subbag A L → A.length ≤ (R.filter (neighbor e A)).length

private theorem partition_perm {α : Type} (p : α → Bool) (L : List α) :
    L.Perm (L.filter p ++ L.filter (fun x => !p x)) := by
  induction L with
  | nil => exact .nil
  | cons a t ih =>
    cases h : p a
    · simp only [List.filter_cons,h,Bool.not_false,if_false,if_true,Bool.false_eq_true]
      exact (List.Perm.cons a ih).trans List.perm_middle.symm
    · simp only [List.filter_cons,h,Bool.not_true,if_false,if_true,Bool.false_eq_true]
      exact .cons a ih

private theorem left_filter_eq {α β : Type} (e : α → β → Bool)
    {U A : List α} (h : Subbag U A) (R : List β) :
    (R.filter (neighbor e A)).filter (neighbor e U) = R.filter (neighbor e U) := by
  rw [List.filter_filter]
  congr 1
  funext y
  cases hN : neighbor e U y
  · simp
  · simp [neighbor_mono e h y hN]

private theorem union_neighbors {α β : Type} (e : α → β → Bool)
    (A U : List α) (R : List β) :
    (R.filter (neighbor e (A++U))).length =
      (R.filter (neighbor e A)).length +
      ((R.filter (fun y => !neighbor e A y)).filter (neighbor e U)).length := by
  induction R with
  | nil => rfl
  | cons y l ih =>
    have h : neighbor e (A++U) y = (neighbor e A y || neighbor e U y) := List.any_append
    cases ha : neighbor e A y <;> cases hu : neighbor e U y <;>
      simp [List.filter_cons,h,ha,hu,ih] <;> omega

private theorem hall_matching {α β : Type} [DecidableEq β] (e : α → β → Bool)
    (L : List α) (R : List β) (h : Hall e L R) :
    ∃ (P : List (α×β)) (E : List β),
      L.Perm (P.map Prod.fst) ∧ R.Perm (P.map Prod.snd ++ E) ∧
        ∀ x ∈ P, e x.1 x.2 = true := by
  suffices hh : ∀ n : Nat, ∀ L : List α, ∀ R : List β, L.length = n → Hall e L R →
      ∃ (P : List (α×β)) (E : List β),
        L.Perm (P.map Prod.fst) ∧ R.Perm (P.map Prod.snd ++ E) ∧
          ∀ x ∈ P, e x.1 x.2 = true by
    exact hh L.length L R rfl h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro L R hL h
    classical
    by_cases ht : ∃ A B, L.Perm (A++B) ∧ 0 < A.length ∧ 0 < B.length ∧
        A.length = (R.filter (neighbor e A)).length
    · obtain ⟨A,B,hAB,ha,hb,hT⟩ := ht
      let V := R.filter (neighbor e A)
      let W := R.filter (fun y => !neighbor e A y)
      have hA : Hall e A V := by
        intro U hU
        have hh := h U (sb_of_perm (sb_app (B := B) hU) hAB)
        rwa [show V.filter (neighbor e U) = R.filter (neighbor e U) from left_filter_eq e hU R]
      have hB : Hall e B W := by
        intro U ⟨C,hC⟩
        have hu : Subbag (A++U) L := ⟨C,hAB.trans (by
          simpa only [List.append_assoc] using hC.append_left A)⟩
        have hh := h (A++U) hu
        rw [List.length_append,union_neighbors e A U R,← hT] at hh
        exact Nat.le_of_add_le_add_left hh
      have hl := hAB.length_eq
      simp only [List.length_append] at hl
      obtain ⟨P₁,E₁,h1l,h1r,h1⟩ := ih A.length (by omega) A V rfl hA
      obtain ⟨P₂,E₂,h2l,h2r,h2⟩ := ih B.length (by omega) B W rfl hB
      have hV : V.length = A.length := hT.symm
      have hE : E₁ = [] := by
        have hl₁ := h1l.length_eq
        have hr₁ := h1r.length_eq
        simp only [List.length_append,List.length_map] at hr₁ hl₁
        apply List.length_eq_zero.mp
        omega
      refine ⟨P₁++P₂,E₂,?_ ,?_ ,?_⟩
      · simpa only [List.map_append] using hAB.trans (h1l.append h2l)
      · rw [hE,List.append_nil] at h1r
        simpa only [List.map_append,List.append_assoc] using (partition_perm (neighbor e A) R).trans (h1r.append h2r)
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact h1 x hx
        · exact h2 x hx
    · cases L with
      | nil => exact ⟨[],R,.nil,.refl _,by simp⟩
      | cons a T =>
        have hN := h [a] ⟨T,.refl _⟩
        have hne : (R.filter (neighbor e [a])) ≠ [] := by
          intro hN'
          simp [hN'] at hN
        obtain ⟨y,hy⟩ : ∃ y, y ∈ R.filter (neighbor e [a]) := by
          cases hh : R.filter (neighbor e [a]) with
          | nil => exact False.elim (hne hh)
          | cons y Y => exact ⟨y,by simp⟩
        obtain ⟨hyR,hye⟩ := List.mem_filter.mp hy
        have he : e a y = true := by simpa [neighbor] using hye
        let S := R.erase y
        have hs : R.Perm (y::S) := List.perm_cons_erase hyR
        have hSmall : Hall e T S := by
          intro U hU
          by_cases hnil : U = []
          · simp [hnil]
          obtain ⟨C,hC⟩ := hU
          have hperm : (a::T).Perm (U++a::C) :=
            (List.Perm.cons a hC).trans List.perm_middle.symm
          have hUL : U.length ≤ (R.filter (neighbor e U)).length := h U ⟨a::C,hperm⟩
          have hUlen : 0 < U.length := by cases U <;> simp_all
          have hne : U.length ≠ (R.filter (neighbor e U)).length := by
            intro hEq
            exact ht ⟨U,a::C,hperm,hUlen,by simp,hEq⟩
          have hlen := (hs.filter (neighbor e U)).length_eq
          cases heU : neighbor e U y <;> simp [List.filter_cons,heU] at hlen <;> omega
        obtain ⟨P,E,hLT,hR,hE⟩ := ih T.length (by simp at hL; omega) T S rfl hSmall
        refine ⟨(a,y)::P,E,?_,?_,?_⟩
        · exact .cons a hLT
        · exact hs.trans (.cons y hR)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact he
          · exact hE x hx

private def allFin : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => (allFin n).map Fin.castSucc ++ [Fin.last n]

private theorem allFin_mem {n : Nat} (i : Fin n) : i ∈ allFin n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [allFin,List.mem_append]
    by_cases h : i.val < n
    · exact Or.inl (List.mem_map.mpr ⟨i.castLT h, ih _, Fin.ext rfl⟩)
    · exact Or.inr (by simpa using (Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega) : i = Fin.last n))

private theorem nd_map {α β : Type} (f : α → β) (hf : ∀ a b, f a = f b → a=b)
    {L : List α} (h : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2⟩
    rintro hh
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hh
    exact h.1 (hf b a he ▸ hb)

private theorem allFin_nd (n : Nat) : (allFin n).Nodup := by
  induction n with
  | zero => simp [allFin]
  | succ n ih =>
    simp only [allFin]
    apply nodup_append_iff.mpr
    refine ⟨nd_map Fin.castSucc (fun _ _ h => Fin.castSucc_inj.mp h) ih,by simp,?_⟩
    intro x hx hh
    have he : x = Fin.last n := by simpa using hh
    obtain ⟨y,_,hey⟩ := List.mem_map.mp hx
    have hab := Fin.castSucc_lt_last y
    rw [hey,he] at hab
    exact (Nat.lt_irrefl _) hab

private theorem allFin_len (n : Nat) : (allFin n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [allFin,ih]

private def sm {α : Type} (L : List α) (f : α → Nat) := (L.map f).sum

private theorem sm_add {α : Type} (L : List α) (f g : α → Nat) :
    sm L (fun x => f x + g x) = sm L f + sm L g := by
  unfold sm
  induction L with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem sm_mul {α : Type} (L : List α) (f : α → Nat) (k : Nat) :
    sm L (fun x => k*f x) = k*sm L f := by
  unfold sm
  induction L with
  | nil => simp
  | cons a l ih => simp [ih,Nat.mul_add]

private theorem sm_zero {α : Type} (L : List α) : sm L (fun _ => 0) = 0 := by
  unfold sm
  induction L <;> simp [*]

private theorem sm_le {α : Type} (L : List α) {f g : α → Nat}
    (h : ∀ x ∈ L, f x ≤ g x) : sm L f ≤ sm L g := by
  induction L with
  | nil => simp [sm]
  | cons a l ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [sm,List.map_cons,List.sum_cons] at ht ⊢
    omega

private theorem sm_swap {α β : Type} (L : List α) (R : List β) (f : α → β → Nat) :
    sm L (fun a => sm R (f a)) = sm R (fun b => sm L (fun a => f a b)) := by
  induction L with
  | nil => simpa [sm] using (sm_zero R).symm
  | cons a l ih =>
    change sm R (f a) + sm l (fun a => sm R (f a)) = _
    rw [ih,← sm_add]
    rfl

private theorem sm_filter {α : Type} (L : List α) (p : α → Bool) (f : α → Nat) :
    sm L (fun x => if p x then f x else 0) = sm (L.filter p) f := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    unfold sm at ih ⊢
    cases h : p a <;> simp [List.filter_cons,h,ih]

private theorem sm_const {α : Type} (L : List α) (x : Nat) :
    sm L (fun _ => x) = x*L.length := by
  induction L with
  | nil => simp [sm]
  | cons a l ih => simp [sm,Nat.mul_add,Nat.add_comm,show (l.map (fun _ => x)).sum = _ from ih]

private theorem sm_fin_range {n : Nat} (f : Fin n → Nat) :
    sm (allFin n) f = ((List.range n).map (fun i => if h : i<n then f ⟨i,h⟩ else 0)).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allFin,sm,List.range_succ,List.map_append,sum_append_eq,List.map_map,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Fin.last,Nat.lt_succ_self,dif_pos]
    congr 1
    rw [show (List.map (f ∘ Fin.castSucc) (allFin n)).sum = sm (allFin n) (f ∘ Fin.castSucc) from rfl,ih]
    congr 1
    apply List.map_congr_left
    intro i hi
    have h := List.mem_range.mp hi
    simp [h, show i < n+1 from by omega,Function.comp_def,Fin.castSucc]

/-- Row and column totals are ordinary finite sums, with the same range convention as residue packing. -/
def transportRowSum {k m : Nat} (z : Fin k → Fin m → Nat) (i : Fin k) : Nat :=
  ((List.range m).map (fun j => if h : j < m then z i ⟨j,h⟩ else 0)).sum

def transportColSum {k m : Nat} (z : Fin k → Fin m → Nat) (j : Fin m) : Nat :=
  ((List.range k).map (fun i => if h : i < k then z ⟨i,h⟩ j else 0)).sum

private def slots {α : Type} (L : List α) (w : Nat) :=
  L.flatMap (fun x => List.replicate w x)

private theorem slots_filter_length {α : Type} (L : List α) (w : Nat) (p : α → Bool) :
    ((slots L w).filter p).length = w*(L.filter p).length := by
  induction L with
  | nil => simp [slots]
  | cons a l ih =>
    have ih' : (List.filter p (l.flatMap (fun x => List.replicate w x))).length = _ := ih
    cases h : p a <;> simp [slots,List.filter_cons,List.filter_append,List.filter_replicate,h,ih',Nat.mul_add,Nat.add_comm]

private theorem slots_length {α : Type} (L : List α) (w : Nat) :
    (slots L w).length = w*L.length := by
  have hh (U : List α) : U.filter (fun _ => true) = U := List.filter_eq_self.mpr (by simp)
  simpa only [hh] using slots_filter_length L w (fun _ => true)

private theorem singletonFilter {α : Type} [DecidableEq α] (L : List α)
    (hnd : L.Nodup) {x : α} (hx : x ∈ L) :
    (L.filter (fun y => decide (y=x))).length = 1 := by
  induction L with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    by_cases h : a = x
    · subst a
      have hh : l.filter (fun y => decide (y=x)) = [] := by
        cases hh : l.filter (fun y => decide (y=x)) with
        | nil => rfl
        | cons z zs =>
          have hm : z ∈ l.filter (fun y => decide (y=x)) := by simp [hh]
          have he := List.mem_filter.mp hm
          exact False.elim (hnd.1 (of_decide_eq_true he.2 ▸ he.1))
      simp [List.filter_cons,hh]
    · have h' : x ∈ l := (List.mem_cons.mp hx).resolve_left (Ne.symm h)
      simp [List.filter_cons,h,ih hnd.2 h']

private theorem sum_one {n : Nat} (x : Fin n) (w : Nat) :
    sm (allFin n) (fun y => if y=x then w else 0) = w := by
  have hh := sm_filter (allFin n) (fun y => decide (y=x)) (fun _ => w)
  simpa [sm_const,singletonFilter _ (allFin_nd n) (allFin_mem x)] using hh

private theorem matching_sum {α : Type} [DecidableEq α] {n : Nat}
    (P : List α) (p : α → Bool) (f : α → Fin n) :
    sm (allFin n) (fun j => P.countP (fun x => p x && decide (f x = j))) = P.countP p := by
  induction P with
  | nil => simpa using sm_zero (allFin n)
  | cons x l ih =>
    simp only [List.countP_cons]
    rw [sm_add,ih]
    cases h : p x
    · simpa [h] using sm_zero (allFin n)
    · have hh := sum_one (f x) 1
      simpa [h,eq_comm] using hh

private theorem hall_of_slopes {k m : Nat} (e : Fin k → Fin m → Bool)
    (r₀ : Fin k → Nat) (c₀ : Fin m → Nat)
    (h : ∀ T, ∃ t ≥ T, ∃ z : Fin k → Fin m → Nat,
      (∀ i j, e i j = false → z i j = 0) ∧
      (∀ i, transportRowSum z i = r₀ i + m*t) ∧
      (∀ j, transportColSum z j = c₀ j + k*t)) :
    Hall e (slots (allFin k) m) (slots (allFin m) k) := by
  intro A hA
  let p : Fin k → Bool := fun x => decide (x ∈ A)
  let q : Fin m → Bool := neighbor e A
  let U := (allFin k).filter p
  let V := (allFin m).filter q
  have hAn : A.length ≤ m*U.length := by
    obtain ⟨B,hB⟩ := hA
    have hh := (hB.filter p).length_eq
    have ha : A.filter p = A := List.filter_eq_self.mpr (by simp [p])
    rw [slots_filter_length,List.filter_append,ha,List.length_append] at hh
    change m*U.length = A.length + _ at hh
    omega
  change A.length ≤ ((slots (allFin m) k).filter q).length
  rw [slots_filter_length]
  suffices hh : m*U.length ≤ k*V.length from Nat.le_trans hAn hh
  let d := sm V c₀
  obtain ⟨t,ht,z,hz,hr,hc⟩ := h (d+1)
  have hz0 : ∀ i ∈ U, ∀ j ∈ allFin m, ¬ q j = true → z i j = 0 := by
    intro i hi j _ hj
    apply hz i j
    cases hij : e i j with
    | false => rfl
    | true =>
      apply False.elim
      apply hj
      have hi' : i ∈ A := of_decide_eq_true (List.mem_filter.mp hi).2
      exact List.any_eq_true.mpr ⟨i,hi',hij⟩
  have hr' : ∀ i, sm (allFin m) (z i) = r₀ i + m*t := by
    intro i
    exact (sm_fin_range _).trans (hr i)
  have hc' : ∀ j, sm (allFin k) (fun i => z i j) = c₀ j + k*t := by
    intro j
    exact (sm_fin_range _).trans (hc j)
  have hRestrict (i : Fin k) (hi : i ∈ U) :
      sm (allFin m) (z i) = sm V (z i) := by
    rw [← sm_filter]
    unfold sm
    congr 1
    apply List.map_congr_left
    intro j hj
    by_cases hq : q j = true
    · simp [hq]
    · simp [hq,hz0 i hi j hj hq]
  have hLeft : sm U (fun i => r₀ i + m*t) = sm V (fun j => sm U (fun i => z i j)) := by
    rw [← sm_swap U V z]
    unfold sm
    congr 1
    apply List.map_congr_left
    intro i hi
    exact (hr' i).symm.trans (hRestrict i hi)
  have hMono (j : Fin m) : sm U (fun i => z i j) ≤ sm (allFin k) (fun i => z i j) := by
    rw [← sm_filter]
    apply sm_le
    intro i _
    by_cases hp : p i = true <;> simp [hp]
  have hIneq := Nat.le_trans (Nat.le_of_eq hLeft) (sm_le V (fun j _ => Nat.le_trans (hMono j) (Nat.le_of_eq (hc' j))))
  rw [sm_add,sm_const,sm_add,sm_const] at hIneq
  have hml : m*t*U.length = m*U.length*t := by ac_rfl
  have hmr : k*t*V.length = k*V.length*t := by ac_rfl
  rw [hml,hmr] at hIneq
  apply Classical.byContradiction
  intro hbad
  have hProd := Nat.mul_le_mul_right t (show k*V.length+1 ≤ m*U.length by omega)
  rw [Nat.add_mul,Nat.one_mul] at hProd
  change sm U r₀ + m*U.length*t ≤ d + k*V.length*t at hIneq
  omega

/-- An affine family feasible at arbitrarily large parameters has a supported
integer matrix realizing the slopes alone. -/
theorem transport_slope {k m : Nat} (allowed : Fin k → Fin m → Prop)
    (r₀ : Fin k → Nat) (c₀ : Fin m → Nat)
    (h : ∀ T, ∃ t ≥ T, ∃ z : Fin k → Fin m → Nat,
      (∀ i j, ¬ allowed i j → z i j = 0) ∧
      (∀ i, transportRowSum z i = r₀ i + m*t) ∧
      (∀ j, transportColSum z j = c₀ j + k*t)) :
    ∃ z : Fin k → Fin m → Nat,
      (∀ i j, ¬ allowed i j → z i j = 0) ∧
      (∀ i, transportRowSum z i = m) ∧
      (∀ j, transportColSum z j = k) := by
  classical
  let e (i : Fin k) (j : Fin m) := decide (allowed i j)
  let L := slots (allFin k) m
  let R := slots (allFin m) k
  have hHall : Hall e L R := by
    apply hall_of_slopes e r₀ c₀
    intro T
    obtain ⟨t,ht,z,hz,hr,hc⟩ := h T
    refine ⟨t,ht,z,?_,hr,hc⟩
    intro i j hij
    apply hz
    simpa [e] using hij
  obtain ⟨P,E,hL,hR,hedge⟩ := hall_matching e L R hHall
  have hsum : L.length = R.length := by
    dsimp [L,R]
    rw [slots_length,slots_length,allFin_len,allFin_len,Nat.mul_comm]
  have hER : E.length = 0 := by
    have hl := hL.length_eq
    have hr := hR.length_eq
    simp only [List.length_map,List.length_append] at hl hr
    omega
  have hR' : R.Perm (P.map Prod.snd) := by
    simpa [List.length_eq_zero.mp hER] using hR
  let z (i : Fin k) (j : Fin m) :=
    P.countP (fun p => decide (p.1=i) && decide (p.2=j))
  refine ⟨z,?_,?_,?_⟩
  · intro i j hnot
    apply Classical.byContradiction
    intro hne
    obtain ⟨a,ha,hh⟩ := List.countP_pos_iff.mp (show 0 < z i j by omega)
    have hpp : a.1 = i ∧ a.2 = j := by simpa using hh
    have he' : allowed a.1 a.2 := of_decide_eq_true (hedge a ha)
    exact hnot (hpp.1 ▸ hpp.2 ▸ he')
  · intro i
    rw [transportRowSum,← sm_fin_range]
    change sm (allFin m) (fun j => P.countP (fun p => decide (p.1=i) && decide (p.2=j))) = m
    rw [matching_sum P (fun p => decide (p.1=i)) Prod.snd]
    have hc := List.countP_map (fun x => decide (x=i)) Prod.fst P
    change (P.map Prod.fst).countP (fun x => decide (x=i)) = P.countP (fun p => decide (p.1=i)) at hc
    rw [← hc,← hL.countP_eq]
    rw [List.countP_eq_length_filter]
    change ((slots (allFin k) m).filter (fun x => decide (x=i))).length = m
    rw [slots_filter_length,singletonFilter _ (allFin_nd k) (allFin_mem i),Nat.mul_one]
  · intro j
    rw [transportColSum,← sm_fin_range (fun i => z i j)]
    change sm (allFin k) (fun i => P.countP (fun p => decide (p.1=i) && decide (p.2=j))) = k
    have hh : (fun i : Fin k => P.countP (fun p => decide (p.1=i) && decide (p.2=j))) =
        (fun i : Fin k => P.countP (fun p => decide (p.2=j) && decide (p.1=i))) := by
      funext i
      congr 1
      funext p
      exact Bool.and_comm _ _
    rw [hh]
    rw [matching_sum P (fun p => decide (p.2=j)) Prod.fst]
    have hc := List.countP_map (fun x => decide (x=j)) Prod.snd P
    change (P.map Prod.snd).countP (fun x => decide (x=j)) = P.countP (fun p => decide (p.2=j)) at hc
    rw [← hc,← hR'.countP_eq]
    rw [List.countP_eq_length_filter]
    change ((slots (allFin m) k).filter (fun x => decide (x=j))).length = k
    rw [slots_filter_length,singletonFilter _ (allFin_nd m) (allFin_mem j),Nat.mul_one]

end ModularWeakSchur
