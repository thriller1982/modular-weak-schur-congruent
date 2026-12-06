import ModularWeakSchur.Defs

namespace ModularWeakSchur

/-! Uniformizing finitely many residue-indexed eventual thresholds. -/

private theorem finite_eventual_uniform (n : Nat) (P : Nat → Nat → Prop)
    (h : ∀ i < n, ∃ t₀, ∀ t ≥ t₀, P i t) :
    ∃ t₀, ∀ i < n, ∀ t ≥ t₀, P i t := by
  induction n with
  | zero =>
    exact ⟨0,fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ n ih =>
    obtain ⟨u,hu⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨v,hv⟩ := h n (Nat.lt_succ_self _)
    refine ⟨max u v,fun i hi t ht => ?_⟩
    by_cases hlt : i < n
    · exact hu i hlt t (Nat.le_trans (Nat.le_max_left _ _) ht)
    · have heq : i = n := by omega
      exact heq.symm ▸ hv t (Nat.le_trans (Nat.le_max_right _ _) ht)

/-- Transfer eventual stability of each residue subsequence under one step to
eventual stability of the original sequence under a shift by its modulus. -/
theorem periodicResidueStep_to_shift (m : Nat) (hm : 0 < m) (P : Nat → Prop)
    (h : ∀ b < m, ∃ T : Nat, ∀ t ≥ T,
      P ((t+1)*m+b) ↔ P ((t+1+1)*m+b)) :
    ∃ Q : Nat, ∀ q ≥ Q, P q ↔ P (q+m) := by
  obtain ⟨T,hT⟩ := finite_eventual_uniform m
    (fun b t => P ((t+1)*m+b) ↔ P ((t+1+1)*m+b)) h
  refine ⟨(T+1)*m, fun q hq => ?_⟩
  let t := q/m - 1
  let b := q%m
  have hb : b < m := Nat.mod_lt _ hm
  have ht0 : T+1 ≤ q/m := (Nat.le_div_iff_mul_le hm).2 hq
  have ht : T ≤ t := by dsimp [t]; omega
  have ht1 : t+1=q/m := by dsimp [t]; omega
  have hs : (t+1)*m+b=q := by
    dsimp [b]
    rw [ht1,Nat.mul_comm]
    exact Nat.div_add_mod _ _
  have hs' : (t+1+1)*m+b=q+m := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have hstep := hT b hb t ht
  rw [hs',hs] at hstep
  exact hstep

/-- Apply the residue-subsequence bridge to the bounded candidate coloring lengths. -/
theorem periodicColoringResidueStep_to_shift (m k : Nat) (hm : 0 < m)
    (h : ∀ b < m, ∀ d ≤ k * extremalExcess m, ∃ T : Nat, ∀ t ≥ T,
      HasValidColoring m k (((t+1)*m+b)*m+1) (k*(((t+1)*m+b)*m+1)+d) ↔
      HasValidColoring m k (((t+1+1)*m+b)*m+1) (k*(((t+1+1)*m+b)*m+1)+d)) :
    ∀ d ≤ k * extremalExcess m, ∃ Q : Nat, ∀ q ≥ Q,
      HasValidColoring m k (q*m+1) (k*(q*m+1)+d) ↔
      HasValidColoring m k ((q+m)*m+1) (k*((q+m)*m+1)+d) := by
  intro d hd
  exact periodicResidueStep_to_shift m hm
    (fun q => HasValidColoring m k (q*m+1) (k*(q*m+1)+d)) (fun b hb => h b hb d hd)

end ModularWeakSchur