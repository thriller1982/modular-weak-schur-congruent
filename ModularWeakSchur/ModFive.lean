import ModularWeakSchur.ModFiveBase
import ModularWeakSchur.ModFiveLower
import ModularWeakSchur.ModFiveUpper

namespace ModularWeakSchur

private theorem length_of_three_residues (A : List Nat) (a b c : Nat)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hs : ∀ x ∈ A, x%5 = a ∨ x%5 = b ∨ x%5 = c) :
    A.length = modFiveCount A a + modFiveCount A b + modFiveCount A c := by
  induction A with
  | nil => rfl
  | cons x L ih =>
    have hL := ih (fun z hz => hs z (List.mem_cons_of_mem _ hz))
    rcases hs x (by simp) with hx | hx | hx <;>
      simp only [modFiveCount, List.countP_cons, List.length_cons, hx] at * <;>
      simp [hab,hac,hbc,Ne.symm hab,Ne.symm hac,Ne.symm hbc] <;> omega

theorem ws5_upper_two (q : Nat) (hq : q ≥ 1) :
    ¬ HasValidColoring 5 2 (5*q+1) (10*q+5) := by
  apply ws5_upper_two_of_support q hq
  intro A hnd hlen hw
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc,_,hcount,hzero⟩ :=
    modFive_extremal_profile hq hnd hlen hw
  have hs : ∀ x ∈ A, x%5 = a ∨ x%5 = b ∨ x%5 = c := by
    intro x hx
    by_cases h1 : x % 5 = a
    · exact Or.inl h1
    by_cases h2 : x % 5 = b
    · exact Or.inr (Or.inl h2)
    by_cases h3 : x % 5 = c
    · exact Or.inr (Or.inr h3)
    have hz := hzero (x%5) (by omega) h1 h2 h3
    exact False.elim (List.countP_eq_zero.mp hz x hx (by simp))
  have hL := length_of_three_residues A a b c hab hac hbc hs
  have hc' : modFiveCount A c ≤ 1 := by rcases hcount with h | h <;> omega
  exact ⟨a,b,ha,hb,by
    change A.length ≤ modFiveCount A a + modFiveCount A b + 1
    omega⟩

theorem ws5_exact_two (q : Nat) (hq : q ≥ 1) :
    IsModularWeakSchur 5 2 (5*q+1) (10*q+4) := by
  refine ⟨ws5_lower_two q,?_⟩
  have h := ws5_upper_two q hq
  exact h

theorem ws5_exact_ge_four (k q : Nat) (hk : k ≥ 4) (hq : q ≥ 1) :
    IsModularWeakSchur 5 k (5*q+1) (k*(5*q+3)) := by
  constructor
  · have h4 := ws5_lower_seed 4 q (by decide) hq
    have h6 := ws5_lower_seed 6 q (by decide) hq
    have h7 := ws5_lower_seed 7 q (by decide) hq
    exact ws5_lower_ge_four_of_seeds q hq
      (by simpa using h4) (by simpa using h6) (by simpa using h7) k hk
  · have hu := ws_upper_congruent 5 k q (by decide) (by omega) hq
    simpa [extremalSize,extremalExcess,Nat.mul_comm,Nat.add_assoc] using hu

theorem ws5_exact_three (q : Nat) (hq : q ≥ 1) :
    IsModularWeakSchur 5 3 (5*q+1) (3*(5*q+3)-1) := by
  constructor
  · have h := ws5_lower_seed 3 q (by decide) hq
    simpa using h
  · rw [show 3*(5*q+3)-1+1 = 3*(5*q+3) by omega]
    exact ws5_upper_three q hq

/-- The ceiling deficit is two for one or two colors, one for three,
and zero from four colors onward. -/
def ws5Value (k q : Nat) : Nat :=
  k*(5*q+3) - (if k ≤ 2 then 2 else if k = 3 then 1 else 0)

/-- Exact modulo-five weak Schur numbers in the congruent regime, for every
positive number of colors and every positive q. -/
theorem ws5_exact_all (k q : Nat) (hk : k ≥ 1) (hq : q ≥ 1) :
    IsModularWeakSchur 5 k (5*q+1) (ws5Value k q) := by
  have hc : k = 1 ∨ k = 2 ∨ k = 3 ∨ k ≥ 4 := by omega
  rcases hc with rfl | rfl | rfl | h4
  · have hval : ws5Value 1 q = 5*q+1 := by simp [ws5Value] <;> omega
    rw [hval]
    exact ws5_exact_one q hq
  · have hval : ws5Value 2 q = 10*q+4 := by simp [ws5Value] <;> omega
    rw [hval]
    exact ws5_exact_two q hq
  · simpa [ws5Value] using ws5_exact_three q hq
  · have h2 : ¬ k ≤ 2 := by omega
    have h3 : k ≠ 3 := by omega
    simpa [ws5Value,h2,h3] using ws5_exact_ge_four k q h4 hq

end ModularWeakSchur
