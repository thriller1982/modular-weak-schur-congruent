import ModularWeakSchur.MultiColor

/-!
# Affine lower-bound certificates for modulus five

Each seed contributes a base and slope matrix indexed by colors and residues.
Lean checks their finite row and column conditions by reduction. The rows at
$q=b+5t$ are obtained by adding $5t$ times the slope matrix, then packed into
an actual interval coloring using the existing residue-spec constructor.
-/

namespace ModularWeakSchur

private abbrev Matrix := List (List Nat)
private def cert : Nat → Nat → Matrix × Matrix
  | 3, 1 => ([[0, 0, 0, 4, 4], [4, 0, 4, 0, 0], [0, 5, 1, 1, 0]], [[0, 0, 0, 2, 3], [3, 0, 2, 0, 0], [0, 3, 1, 1, 0]])
  | 3, 2 => ([[0, 6, 6, 0, 1], [6, 0, 1, 0, 6], [1, 2, 1, 8, 0]], [[0, 2, 3, 0, 0], [2, 0, 0, 0, 3], [1, 1, 0, 3, 0]])
  | 3, 3 => ([[0, 0, 9, 0, 9], [0, 6, 1, 11, 0], [10, 5, 1, 0, 1]], [[0, 0, 2, 0, 3], [0, 2, 0, 3, 0], [3, 1, 1, 0, 0]])
  | 3, 4 => ([[0, 0, 0, 14, 9], [0, 9, 14, 0, 0], [13, 5, 0, 0, 4]], [[0, 0, 0, 3, 2], [0, 2, 3, 0, 0], [3, 1, 0, 0, 1]])
  | 3, 5 => ([[0, 0, 0, 14, 14], [16, 1, 11, 0, 0], [0, 16, 6, 3, 2]], [[0, 0, 0, 2, 3], [3, 0, 2, 0, 0], [0, 3, 1, 1, 0]])
  | 4, 1 => ([[0, 0, 0, 4, 4], [0, 0, 6, 1, 1], [0, 6, 1, 0, 1], [6, 1, 0, 1, 0]], [[0, 0, 0, 4, 1], [0, 0, 2, 0, 3], [0, 3, 2, 0, 0], [4, 1, 0, 0, 0]])
  | 4, 2 => ([[0, 0, 0, 4, 9], [0, 0, 11, 1, 1], [1, 11, 0, 1, 0], [9, 0, 0, 4, 0]], [[0, 0, 0, 2, 3], [0, 0, 4, 0, 1], [1, 4, 0, 0, 0], [3, 0, 0, 2, 0]])
  | 4, 3 => ([[0, 0, 0, 4, 14], [0, 0, 14, 4, 0], [0, 11, 1, 6, 0], [14, 4, 0, 0, 0]], [[0, 0, 0, 1, 4], [0, 0, 4, 1, 0], [0, 3, 0, 2, 0], [4, 1, 0, 0, 0]])
  | 4, 4 => ([[0, 0, 0, 9, 14], [0, 0, 19, 0, 4], [4, 19, 0, 0, 0], [14, 0, 0, 9, 0]], [[0, 0, 0, 2, 3], [0, 0, 4, 0, 1], [1, 4, 0, 0, 0], [3, 0, 0, 2, 0]])
  | 4, 5 => ([[0, 0, 16, 1, 11], [0, 6, 1, 21, 0], [1, 16, 0, 0, 11], [21, 1, 6, 0, 0]], [[0, 0, 3, 0, 2], [0, 1, 0, 4, 0], [0, 3, 0, 0, 2], [4, 0, 1, 0, 0]])
  | 6, 1 => ([[0, 0, 0, 4, 4], [0, 0, 0, 4, 4], [0, 0, 6, 1, 1], [1, 6, 0, 1, 0], [4, 0, 4, 0, 0], [4, 4, 0, 0, 0]], [[0, 0, 0, 1, 4], [0, 0, 0, 5, 0], [0, 0, 3, 0, 2], [0, 5, 0, 0, 0], [2, 0, 3, 0, 0], [4, 1, 0, 0, 0]])
  | 6, 2 => ([[0, 0, 0, 4, 9], [0, 0, 6, 1, 6], [0, 0, 9, 4, 0], [0, 6, 1, 6, 0], [4, 9, 0, 0, 0], [11, 1, 0, 1, 0]], [[0, 0, 0, 3, 2], [0, 0, 1, 0, 4], [0, 0, 5, 0, 0], [0, 2, 0, 3, 0], [1, 4, 0, 0, 0], [5, 0, 0, 0, 0]])
  | 6, 3 => ([[0, 0, 0, 4, 14], [0, 0, 11, 1, 6], [0, 1, 0, 16, 1], [1, 16, 0, 1, 0], [6, 1, 11, 0, 0], [14, 4, 0, 0, 0]], [[0, 0, 0, 1, 4], [0, 0, 3, 0, 2], [0, 0, 0, 5, 0], [0, 5, 0, 0, 0], [2, 0, 3, 0, 0], [4, 1, 0, 0, 0]])
  | 6, 4 => ([[0, 0, 0, 4, 19], [0, 0, 16, 1, 6], [0, 1, 1, 21, 0], [0, 11, 11, 0, 1], [6, 16, 0, 1, 0], [21, 0, 0, 1, 1]], [[0, 0, 0, 1, 4], [0, 0, 3, 0, 2], [0, 0, 0, 5, 0], [0, 2, 3, 0, 0], [1, 4, 0, 0, 0], [5, 0, 0, 0, 0]])
  | 6, 5 => ([[0, 0, 0, 4, 24], [0, 0, 0, 19, 9], [0, 4, 24, 0, 0], [0, 16, 1, 11, 0], [14, 14, 0, 0, 0], [19, 0, 9, 0, 0]], [[0, 0, 0, 0, 5], [0, 0, 0, 4, 1], [0, 0, 5, 0, 0], [0, 3, 0, 2, 0], [2, 3, 0, 0, 0], [4, 0, 1, 0, 0]])
  | 7, 1 => ([[0, 0, 0, 4, 4], [0, 0, 0, 4, 4], [0, 0, 6, 1, 1], [0, 6, 1, 0, 1], [1, 6, 0, 1, 0], [4, 0, 4, 0, 0], [6, 0, 0, 1, 1]], [[0, 0, 0, 2, 3], [0, 0, 0, 5, 0], [0, 0, 1, 0, 4], [0, 2, 3, 0, 0], [0, 5, 0, 0, 0], [2, 0, 3, 0, 0], [5, 0, 0, 0, 0]])
  | 7, 2 => ([[0, 0, 0, 4, 9], [0, 0, 0, 4, 9], [0, 0, 4, 9, 0], [0, 4, 9, 0, 0], [0, 11, 1, 1, 0], [9, 0, 4, 0, 0], [9, 4, 0, 0, 0]], [[0, 0, 0, 0, 5], [0, 0, 0, 3, 2], [0, 0, 1, 4, 0], [0, 2, 3, 0, 0], [0, 5, 0, 0, 0], [2, 0, 3, 0, 0], [5, 0, 0, 0, 0]])
  | 7, 3 => ([[0, 0, 0, 4, 14], [0, 0, 0, 9, 9], [0, 1, 16, 0, 1], [0, 11, 1, 6, 0], [0, 14, 4, 0, 0], [11, 0, 0, 6, 1], [14, 0, 4, 0, 0]], [[0, 0, 0, 0, 5], [0, 0, 0, 3, 2], [0, 0, 5, 0, 0], [0, 4, 0, 1, 0], [0, 3, 2, 0, 0], [2, 0, 0, 3, 0], [5, 0, 0, 0, 0]])
  | 7, 4 => ([[0, 0, 0, 4, 19], [0, 0, 0, 14, 9], [0, 0, 9, 14, 0], [0, 0, 19, 0, 4], [4, 19, 0, 0, 0], [9, 14, 0, 0, 0], [19, 0, 4, 0, 0]], [[0, 0, 0, 0, 5], [0, 0, 0, 3, 2], [0, 0, 1, 4, 0], [0, 0, 5, 0, 0], [0, 5, 0, 0, 0], [3, 2, 0, 0, 0], [4, 0, 1, 0, 0]])
  | 7, 5 => ([[0, 0, 0, 4, 24], [0, 0, 0, 14, 14], [0, 0, 9, 19, 0], [0, 0, 26, 1, 1], [1, 26, 0, 1, 0], [14, 14, 0, 0, 0], [24, 0, 4, 0, 0]], [[0, 0, 0, 0, 5], [0, 0, 0, 3, 2], [0, 0, 1, 4, 0], [0, 0, 5, 0, 0], [0, 5, 0, 0, 0], [3, 2, 0, 0, 0], [4, 0, 1, 0, 0]])
  | _, _ => ([], [])

private def entry (a : Matrix) (i r : Nat) : Nat := (a.getD i []).getD r 0
private def csum (f : Nat → Nat) : Nat := f 0 + f 1 + f 2 + f 3 + f 4
private def charge (f : Nat → Nat) : Nat := f 1 + 2*f 2 + 3*f 3 + 4*f 4
private def ccol (k : Nat) (f : Nat → Nat) : Nat := ((List.range k).map f).sum
private def deficit (k : Nat) : Nat := if k = 3 then 1 else 0
private def short (k i : Nat) : Bool := k == 3 && i == 2

private def StaticRow (a b : Nat → Nat) (l : Nat) (s : Bool) : Prop :=
  csum a = l + (if s then 1 else 2) ∧ csum b = 5 ∧
  if s then
    ∀ x : Fin 5, (2*x.val)%5 = (charge a)%5 → a x.val = 0 ∧ b x.val = 0
  else
    ∀ x y : Fin 5, (2*x.val+y.val)%5 = (charge a)%5 →
      (a x.val = 0 ∧ b x.val = 0) ∨ (a y.val = 0 ∧ b y.val = 0) ∨
      (x = y ∧ a x.val ≤ 1 ∧ b x.val = 0)

private instance (a b : Nat → Nat) (l : Nat) (s : Bool) : Decidable (StaticRow a b l s) := by
  unfold StaticRow
  cases s <;> simp only [Bool.false_eq_true, if_false, if_true] <;> infer_instance

private def inv5 (n r : Nat) : Nat := n/5 + if 1 ≤ r ∧ r ≤ n%5 then 1 else 0

private def Good (k b : Nat) : Prop :=
  (∀ i : Fin k, StaticRow (entry (cert k b).1 i.val) (entry (cert k b).2 i.val)
    (5*b+1) (short k i.val)) ∧
  ∀ r : Fin 5,
    ccol k (fun i => entry (cert k b).1 i r.val) = inv5 (k*(5*b+3)-deficit k) r.val ∧
    ccol k (fun i => entry (cert k b).2 i r.val) = k

private instance (k b : Nat) : Decidable (Good k b) := by
  unfold Good
  infer_instance

private theorem certificate_good {k b : Nat}
    (hk : k=3 ∨ k=4 ∨ k=6 ∨ k=7) (hb : 1 ≤ b) (hb' : b ≤ 5) : Good k b := by
  have h : b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 := by omega
  rcases hk with rfl | rfl | rfl | rfl <;>
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

private def profile (B : List Nat) (r : Nat) := B.countP (fun x => decide (x % 5 = r))

private theorem profile_len (B : List Nat) : csum (profile B) = B.length := by
  induction B with
  | nil => rfl
  | cons a t ih =>
    have h : a%5=0 ∨ a%5=1 ∨ a%5=2 ∨ a%5=3 ∨ a%5=4 := by omega
    unfold csum at ih ⊢
    unfold profile at ih ⊢
    rcases h with h | h | h | h | h <;> simp [List.countP_cons, h] <;> omega

private theorem profile_sum (B : List Nat) : (charge (profile B))%5 = B.sum%5 := by
  rw [sum_mod_eq_weighted_range 5 (by omega) B]
  have hr : List.range 5 = [0,1,2,3,4] := rfl
  simp [hr, charge, profile, Nat.add_assoc]

private theorem complement_perm {A B : List Nat} (hA : A.Nodup)
    (hsub : ∀ a ∈ A, a ∈ B) : ∃ Z, B.Perm (A ++ Z) := by
  induction A generalizing B with
  | nil => exact ⟨B, .refl _⟩
  | cons a t ih =>
    have ha := hsub a (by simp)
    rw [List.nodup_cons] at hA
    have ht : ∀ x ∈ t, x ∈ B.erase a := by
      intro x hx
      exact (List.mem_erase_of_ne (by intro h; exact hA.1 (h ▸ hx))).mpr
        (hsub x (by simp [hx]))
    obtain ⟨Z,hZ⟩ := ih hA.2 ht
    exact ⟨Z,(List.perm_cons_erase ha).trans (.cons a hZ)⟩

private theorem profile_pos {B : List Nat} {y : Nat} (hy : y ∈ B) :
    0 < profile B (y%5) := by
  exact List.countP_pos_iff.mpr ⟨y,hy,by simp⟩

private theorem profile_two {B : List Nat} {x y : Nat} (hx : x ∈ B) (hy : y ∈ B)
    (hne : x ≠ y) (hr : x%5 = y%5) : 2 ≤ profile B (x%5) := by
  have hp := List.perm_cons_erase hx
  have hmem : y ∈ B.erase x := (List.mem_erase_of_ne hne.symm).mpr hy
  have hpos := profile_pos hmem
  rw [← hr] at hpos
  unfold profile at hpos ⊢
  rw [hp.countP_eq]
  rw [List.countP_cons]
  have hh : decide (x%5=x%5) = true := by simp
  rw [hh,if_pos rfl]
  omega

private theorem row_weakly_free {B : List Nat} {q : Nat} {s : Bool}
    (hnd : B.Nodup) (hlen : B.length = 5*q+1+(if s then 1 else 2))
    (hshort : s = true → ∀ x : Fin 5, (2*x.val)%5 = B.sum%5 → profile B x.val = 0)
    (hlong : s = false → ∀ x y : Fin 5, (2*x.val+y.val)%5 = B.sum%5 →
      profile B x.val = 0 ∨ profile B y.val = 0 ∨ (x = y ∧ profile B x.val ≤ 1)) :
    IsWeaklySumFree 5 (5*q+1) B := by
  rintro ⟨X,y,hX,hXY,hsub,hsum⟩
  obtain ⟨Z,hZ⟩ := complement_perm hXY hsub
  have hZlen := hZ.length_eq
  have hZsum := perm_sum_eq hZ
  simp only [List.length_append, List.length_cons, hX] at hZlen
  simp only [List.cons_append, List.sum_cons, sum_append_eq] at hZsum
  have hy : y ∈ B := hsub _ (by simp)
  have hypos := profile_pos hy
  let r : Fin 5 := ⟨y%5, by omega⟩
  cases s with
  | true =>
    have hz0 : Z.length = 0 := by simp at hlen; omega
    have hnil : Z = [] := by cases Z <;> simp_all
    simp [hnil] at hZsum
    have hh : (2*r.val)%5 = B.sum%5 := by dsimp [r]; omega
    have hz := hshort rfl r hh
    exact (Nat.ne_of_gt hypos) hz
  | false =>
    have hone : Z.length = 1 := by simp at hlen; omega
    have hx : ∃ z, Z = [z] := by
      cases Z with
      | nil => simp at hone
      | cons a t =>
        cases t with
        | nil => exact ⟨a,rfl⟩
        | cons b t => simp at hone
    obtain ⟨z,rfl⟩ := hx
    simp at hZsum
    have hzB : z ∈ B := hZ.mem_iff.mpr (by simp)
    have hZnd := hZ.nodup_iff.mp hnd
    have hne : y ≠ z := by
      intro heq
      have hh := (List.nodup_cons.mp hZnd).1
      exact hh (List.mem_append.mpr (Or.inr (by simp [heq])))
    let v : Fin 5 := ⟨z%5, by omega⟩
    have hh : (2*r.val+v.val)%5 = B.sum%5 := by dsimp [r,v]; omega
    rcases hlong rfl r v hh with he | he | ⟨he,hle⟩
    · exact (Nat.ne_of_gt hypos) he
    · exact (Nat.ne_of_gt (profile_pos hzB)) he
    · have hres : y%5 = z%5 := congrArg Fin.val he
      have htwo := profile_two hy hzB hne hres
      exact (Nat.not_succ_le_self 1) (Nat.le_trans htwo hle)


private def liftRow (a b : Nat → Nat) (t r : Nat) := a r + (5*t)*b r

private theorem liftRow_len (a b : Nat → Nat) (t : Nat) :
    csum (liftRow a b t) = csum a + (5*t)*csum b := by
  simp only [csum, liftRow, Nat.mul_add]
  omega

private theorem charge_lift (a b : Nat → Nat) (t : Nat) :
    (charge (liftRow a b t))%5 = (charge a)%5 := by
  have h : charge (liftRow a b t) = charge a + 5*(t * charge b) := by
    simp only [charge, liftRow, Nat.mul_add, Nat.mul_assoc]
    have hn (r : Nat) (n : Nat) : n * (5 * (t * b r)) = 5 * (t * (n * b r)) := by
      ac_rfl
    simp only [hn]
    omega
  rw [h]
  omega

private theorem row_sound {a b : Nat → Nat} {s : Bool} {q t : Nat}
    (h : StaticRow a b (5*q+1) s) (B : List Nat) (hnd : B.Nodup)
    (hp : ∀ r : Fin 5, profile B r.val = liftRow a b t r.val) :
    IsWeaklySumFree 5 (5*(q+5*t)+1) B := by
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have h4 := hp 4
  change profile B 0 = liftRow a b t 0 at h0
  change profile B 1 = liftRow a b t 1 at h1
  change profile B 2 = liftRow a b t 2 at h2
  change profile B 3 = liftRow a b t 3 at h3
  change profile B 4 = liftRow a b t 4 at h4
  have hlen : B.length = 5*(q+5*t)+1+(if s then 1 else 2) := by
    rw [← profile_len B]
    have hh : csum (profile B) = csum (liftRow a b t) := by
      simp only [csum, h0, h1, h2, h3, h4]
    rw [hh,liftRow_len a b t,h.1,h.2.1, Nat.mul_comm (5*t) 5]
    omega
  have hsum : B.sum%5 = (charge a)%5 := by
    rw [← profile_sum B]
    have hh : charge (profile B) = charge (liftRow a b t) := by
      simp only [charge, h1, h2, h3, h4]
    rw [hh,charge_lift]
  apply row_weakly_free hnd hlen
  · intro hs x hx
    rw [hsum] at hx
    have hs' := h.2.2
    rw [hs, if_pos rfl] at hs'
    obtain ⟨ha,hb⟩ := hs' x hx
    simp [hp x, liftRow, ha, hb]
  · intro hs x y hx
    rw [hsum] at hx
    have hs' := h.2.2
    rw [hs, if_neg (by decide : false ≠ true)] at hs'
    rcases hs' x y hx with ⟨hxa,hxb⟩ | ⟨hya,hyb⟩ | ⟨he,hxa,hxb⟩
    · exact Or.inl (by simp [hp x,liftRow,hxa,hxb])
    · exact Or.inr (Or.inl (by simp [hp y,liftRow,hya,hyb]))
    · exact Or.inr (Or.inr ⟨he,by simpa [hp x,liftRow,hxb] using hxa⟩)

private theorem ccol_affine (k : Nat) (a b : Nat → Nat) (w : Nat) :
    ccol k (fun i => a i + w*b i) = ccol k a + w*ccol k b := by
  unfold ccol
  induction List.range k with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]
    omega

private def seedSpec (k b t : Nat) (i : Fin k) (r : Fin 5) : Nat :=
  liftRow (entry (cert k b).1 i.val) (entry (cert k b).2 i.val) t r.val

private theorem seed_at (k b t : Nat) (hk : k=3 ∨ k=4 ∨ k=6 ∨ k=7)
    (hb : 1 ≤ b) (hb' : b ≤ 5) :
    HasValidColoring 5 k (5*(b+5*t)+1) (k*(5*(b+5*t)+3)-deficit k) := by
  let n := k*(5*(b+5*t)+3)-deficit k
  let n₀ := k*(5*b+3)-deficit k
  have hk1 : k ≥ 1 := by omega
  have hg := certificate_good hk hb hb'
  have hn : n = n₀ + 25*k*t := by
    rcases hk with rfl | rfl | rfl | rfl <;>
      simp [n,n₀,deficit] <;> omega
  have hspec : ∀ r : Fin 5,
      ((List.range k).map (fun i => if hi : i < k then seedSpec k b t ⟨i,hi⟩ r else 0)).sum =
      resCount n 5 r.val := by
    intro r
    have heq : (List.range k).map (fun i => if hi : i < k then seedSpec k b t ⟨i,hi⟩ r else 0) =
        (List.range k).map (fun i => entry (cert k b).1 i r.val + (5*t)*entry (cert k b).2 i r.val) := by
      rw [List.map_congr_left]
      intro i hi
      simp [List.mem_range.mp hi,seedSpec,liftRow]
    rw [heq, ← show ccol k _ = ((List.range k).map _).sum from rfl, ccol_affine]
    rw [(hg.2 r).1,(hg.2 r).2,resCount_formula n 5 r.val (by omega) r.isLt,hn]
    change inv5 n₀ r.val + (5*t)*k =
      (n₀+25*k*t)/5 + (if 1 ≤ r.val ∧ r.val ≤ (n₀+25*k*t)%5 then 1 else 0)
    have hmul : 25*k*t = 5*((5*t)*k) := by
      change (5*5)*k*t = _
      ac_rfl
    rw [hmul]
    unfold inv5
    have hh : (n₀+5*((5*t)*k))%5 = n₀%5 := by omega
    rw [hh]
    have hq : (n₀+5*((5*t)*k))/5 = n₀/5 + (5*t)*k := by omega
    rw [hq]
    omega
  refine validColoring_of_residueSpec (n := n) (by omega) hk1 (seedSpec k b t) hspec ?_
  intro c _ hsol
  let B := (natRange1 n).filter (fun x => decide (packColor (by omega) hk1 (seedSpec k b t) x = c))
  have hB : B.Nodup := (natRange1_nodup n).filter _
  have hp (r : Fin 5) : profile B r.val = seedSpec k b t c r :=
    packColor_class_countP (by omega) hk1 (seedSpec k b t) hspec c r
  have hwsf : IsWeaklySumFree 5 (5*(b+5*t)+1) B := row_sound (hg.1 c) B hB hp
  apply hwsf
  rcases hsol with ⟨X,y,hX,hnd,hsub,hsum⟩
  refine ⟨X,y,hX,hnd,fun x hx => ?_,hsum⟩
  obtain ⟨ha,hb,hc⟩ := hsub x hx
  exact List.mem_filter.mpr ⟨mem_natRange1_iff.mpr ⟨ha,hb⟩,decide_eq_true hc⟩

/-- The four seed color counts that are not supplied by the block constructions. -/
theorem ws5_lower_seed (k q : Nat) (hk : k=3 ∨ k=4 ∨ k=6 ∨ k=7) (hq : q ≥ 1) :
    HasValidColoring 5 k (5*q+1) (k*(5*q+3)-(if k=3 then 1 else 0)) := by
  let b := (q-1)%5+1
  let t := (q-1)/5
  have hb : 1 ≤ b := by omega
  have hb' : b ≤ 5 := by omega
  have heq : q = b+5*t := by dsimp [b,t]; omega
  have h := seed_at k b t hk hb hb'
  rw [← heq] at h
  exact h

end ModularWeakSchur
