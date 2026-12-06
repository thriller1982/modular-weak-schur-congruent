/-!
# Core Definitions for Modular Generalized Weak Schur Numbers

This module defines weakly `l`-sum-free sets modulo `m`, modular generalized
weak Schur numbers `WS_m(k, l)`, the congruent extremal size function
`extremalSize m l`, and basic list/permutation helpers in pure Lean 4.14.
-/

namespace ModularWeakSchur

/-- A list `A` has a weak `l`-Schur solution modulo `m` if there exist
    pairwise distinct elements `y, x_1, ..., x_l ∈ A` such that
    `x_1 + ... + x_l ≡ y (mod m)`. -/
def HasWeakSchurSol (m l : Nat) (A : List Nat) : Prop :=
  ∃ (X : List Nat) (y : Nat),
    X.length = l ∧ (y :: X).Nodup ∧ (∀ a ∈ y :: X, a ∈ A) ∧ X.sum % m = y % m

/-- A list `A` is weakly `l`-sum-free modulo `m` if it contains no weak
    `l`-Schur solution modulo `m`. -/
def IsWeaklySumFree (m l : Nat) (A : List Nat) : Prop :=
  ¬ HasWeakSchurSol m l A

/-- Predicate version of `HasWeakSchurSol` for subsets `S : Nat → Prop`. -/
def HasWeakSchurSolPred (m l : Nat) (S : Nat → Prop) : Prop :=
  ∃ (X : List Nat) (y : Nat),
    X.length = l ∧ (y :: X).Nodup ∧ (∀ a ∈ y :: X, S a) ∧ X.sum % m = y % m

/-- A `k`-coloring `χ : Nat → Fin k` of `{1, ..., n}` is valid for `(m, l)`
    if every color class is weakly `l`-sum-free modulo `m`. -/
def ValidColoring (m k l n : Nat) (χ : Nat → Fin k) : Prop :=
  ∀ c : Fin k, ¬ HasWeakSchurSolPred m l (fun x => 1 ≤ x ∧ x ≤ n ∧ χ x = c)

/-- Existence of a valid `k`-coloring of `{1, ..., n}` avoiding weak
    `l`-Schur solutions modulo `m`. -/
def HasValidColoring (m k l n : Nat) : Prop :=
  ∃ χ : Nat → Fin k, ValidColoring m k l n χ

/-- `IsModularWeakSchur m k l n` states that `WS_m(k, l) = n`:
    `{1, ..., n}` admits a valid `k`-coloring while `{1, ..., n + 1}` does not. -/
def IsModularWeakSchur (m k l n : Nat) : Prop :=
  HasValidColoring m k l n ∧ ¬ HasValidColoring m k l (n + 1)

/-- Extremal excess above `l` for weakly `l`-sum-free sets modulo `m`
    in the congruent regime `l ≡ 1 (mod m)` (`m ≥ 2`). -/
def extremalExcess (m : Nat) : Nat :=
  if m ≤ 3 then 1 else if m = 4 then 2 else m - 3

/-- Exact maximum cardinality `M_m(l)` of a weakly `l`-sum-free set modulo `m`
    when `m ≥ 2` and `l = q * m + 1` (`q ≥ 1`). -/
def extremalSize (m l : Nat) : Nat :=
  l + extremalExcess m

theorem HasWeakSchurSol.mono {m l : Nat} {A B : List Nat}
    (hAB : ∀ a ∈ A, a ∈ B) (h : HasWeakSchurSol m l A) :
    HasWeakSchurSol m l B := by
  rcases h with ⟨X, y, hlen, hnd, hsub, hsum⟩
  exact ⟨X, y, hlen, hnd, fun a ha => hAB a (hsub a ha), hsum⟩

theorem HasWeakSchurSol.of_perm {m l : Nat} {A B : List Nat}
    (hperm : A.Perm B) (h : HasWeakSchurSol m l A) :
    HasWeakSchurSol m l B :=
  h.mono (fun _ ha => hperm.mem_iff.mp ha)

theorem HasWeakSchurSolPred.mono {m l : Nat} {S T : Nat → Prop}
    (hST : ∀ a, S a → T a) (h : HasWeakSchurSolPred m l S) :
    HasWeakSchurSolPred m l T := by
  rcases h with ⟨X, y, hlen, hnd, hsub, hsum⟩
  exact ⟨X, y, hlen, hnd, fun a ha => hST a (hsub a ha), hsum⟩

theorem hasWeakSchurSol_iff_pred (m l : Nat) (A : List Nat) :
    HasWeakSchurSol m l A ↔ HasWeakSchurSolPred m l (fun a => a ∈ A) :=
  Iff.rfl

theorem hasWeakSchurSol_of_pred_list {m l : Nat} {S : Nat → Prop} {A : List Nat}
    (hA : ∀ a ∈ A, S a) (h : HasWeakSchurSol m l A) :
    HasWeakSchurSolPred m l S :=
  HasWeakSchurSolPred.mono hA h

theorem perm_sum_eq {A B : List Nat} (h : A.Perm B) : A.sum = B.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [List.sum_cons, ih]
  | swap _ _ _ => simp [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α]
    {A B : List α} (hnd : A.Nodup) (hsub : ∀ a ∈ A, a ∈ B) :
    A.length ≤ B.length := by
  induction A generalizing B with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have haB : a ∈ B := hsub a (List.mem_cons_self a t)
    have hsub' : ∀ x ∈ t, x ∈ B.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih hnd.2 hsub'
    have hlen : (B.erase a).length = B.length - 1 := List.length_erase_of_mem haB
    have hpos : 0 < B.length := List.length_pos_of_mem haB
    rw [List.length_cons]
    omega

theorem mem_of_nodup_length_eq_bound
    {S : List Nat} {p : Nat}
    (hnd : S.Nodup) (hbd : ∀ r ∈ S, r < p) (hlen : S.length = p) :
    ∀ r, r < p → r ∈ S := by
  intro r hr
  exact Classical.byContradiction fun hrS => by
    have hnd' : (r :: S).Nodup := List.nodup_cons.mpr ⟨hrS, hnd⟩
    have hsub : ∀ x ∈ r :: S, x ∈ List.range p := by
      intro x hx
      rw [List.mem_range]
      rcases List.mem_cons.mp hx with rfl | hxS
      · exact hr
      · exact hbd x hxS
    have hle := nodup_length_le_of_subset hnd' hsub
    rw [List.length_cons, List.length_range, hlen] at hle
    omega

theorem sum_mod_eq_map_mod_sum (L : List Nat) (m : Nat) :
    L.sum % m = (L.map (· % m)).sum % m := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.map_cons]
    rw [Nat.add_mod, ih]
    symm
    rw [Nat.add_mod, Nat.mod_mod]

end ModularWeakSchur
