import EC2.ClosedCore

/-! The sign choice and both terms of the chain (23)–(24). -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix
namespace EC2.Closed
open ConcurrenceGeometry

theorem positive_maximizer (ρ : MState (Q × Q)) (n m : Vec3) :
    ∃ u v : Vec3, sqLength u = 1 ∧ sqLength v = 1 ∧ dot3 n u = 0 ∧ dot3 m v = 0 ∧
      dot3 u ((correlationMatrix ρ).mulVec v) = transverseBound ρ n m := by
  obtain ⟨u,v,hu,hv,hn,hm,h⟩ := transverseBound_attained ρ n m
  rcases le_total 0 (dot3 u ((correlationMatrix ρ).mulVec v)) with hp|hp
  · exact ⟨u,v,hu,hv,hn,hm,(h.trans (abs_of_nonneg hp)).symm⟩
  have hneg (x : Vec3) : dot3 (-u) x = -dot3 u x := by simp [dot3];ring
  refine ⟨-u,v,?_,hv,?_,hm,?_⟩
  · simpa [sqLength,dot3] using hu
  · rw [dot3_comm,hneg,dot3_comm,hn,neg_zero]
  · rw [hneg,h,abs_of_nonpos hp]

theorem positive_measurement (ρ : MState (Q × Q)) (n m : Vec3)
    (hn : IsMarginalAxis (marginalBlochA ρ) n)
    (hm : IsMarginalAxis (marginalBlochB ρ) m) :
    ∃ U V : unitaryGroup Q ℂ, BalancedMeasurement ρ U V (transverseBound ρ n m) := by
  obtain ⟨u,v,hu,hv,hnu,hmv,hmax⟩ := positive_maximizer ρ n m
  obtain ⟨U,hU⟩ := Pauli.exists_axis_unitary u hu
  obtain ⟨V,hV⟩ := Pauli.exists_axis_unitary v hv
  have hu' : Pauli.rotation U⁻¹ u = Pauli.zAxis := by rw [← hU, Pauli.rotation_inverse]
  have hv' : Pauli.rotation V⁻¹ v = Pauli.zAxis := by rw [← hV, Pauli.rotation_inverse]
  have hA0 : dot3 (marginalBlochA ρ) u = 0 := by
    obtain ⟨_,α,ha⟩ := hn
    rw [ha,dot3_comm]
    exact transverse_parallel n u α hnu
  have hB0 : dot3 (marginalBlochB ρ) v = 0 := by
    obtain ⟨_,β,hb⟩ := hm
    rw [hb,dot3_comm]
    exact transverse_parallel m v β hmv
  have hA := marginal_expectation_left_localConj ρ U⁻¹ V⁻¹ u
  have hB := marginal_expectation_right_localConj ρ U⁻¹ V⁻¹ v
  rw [hu', hA0] at hA
  rw [hv', hB0] at hB
  have hc := correlation_localConj ρ U⁻¹ V⁻¹ u v
  rw [hu', hv',hmax] at hc
  obtain ⟨h00,h11,h01,h10⟩ := measurementProbability_balanced
    (localConj ρ U⁻¹ V⁻¹) hA hB
  rw [← hc]
  exact ⟨U⁻¹,V⁻¹,h00,h11,h01,h10⟩

theorem measurement_chain {a b : Type} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b]
    (ψ : Ket ((Q × a) × (Q × b))) (n m : Vec3)
    (hn : IsMarginalAxis (marginalBlochA (marginalAB (MState.pure ψ))) n)
    (hm : IsMarginalAxis (marginalBlochB (marginalAB (MState.pure ψ))) m) :
    let ρ := marginalAB (MState.pure ψ)
    let κ := transverseBound ρ n m
    ∃ U V : unitaryGroup Q ℂ,
      let Z := coefficientMatrix (qubitBasisKet ψ U V)
      let w := ∑ i : Q, ∑ j : Q, weightedBlockEntropy (matrixBlock Z i j)
      BalancedMeasurement ρ U V κ ∧
      formationBits ρ + w ≤ Entropy.wBits κ + w ∧
      Entropy.wBits κ + w ≤ entropyBits (MState.pure ψ).traceRight := by
  let ρ := marginalAB (MState.pure ψ)
  let κ := transverseBound ρ n m
  obtain ⟨U,V,hb⟩ := positive_measurement ρ n m hn hm
  have hk : 0 ≤ κ := transverseBound_nonneg ρ n m
  have hu : κ ≤ 1 := (le_abs_self κ).trans hb.abs_le_one
  refine ⟨U,V,hb,?_,?_⟩
  · rw [wootters_formation]
    exact add_le_add_left (Entropy.wBits_monotoneOn
      ⟨concurrence_nonneg ρ,concurrence_le_one ρ⟩ ⟨hk,hu⟩ (fixed_axis_concurrence ρ n m hn hm)) _
  let Z := coefficientMatrix (qubitBasisKet ψ U V)
  have hw (i j : Q) :
      matrixWeight (matrixBlock Z i j) = measurementProbability (localConj ρ U V) i j := by
    rw [show Z = _ from rfl, matrixBlock_weight_eq_AB_probability, pure_qubitBasisKet,
      marginalAB_qubitBasisChange]
  have h := balanced_block_entropy Z ((1+κ)/2) ((1-κ)/2)
    (coefficientMatrix_weight _) (by rw [hw,hb.p00];unfold κ;ring)
    (by rw [hw,hb.p01];unfold κ;ring) (by rw [hw,hb.p10];unfold κ;ring)
    (by rw [hw,hb.p11];unfold κ;ring) (by ring)
  rw [show (1+κ)/2 - (1-κ)/2 = κ by ring,abs_of_nonneg hk,gramState,
    ketOfMatrix_coefficientMatrix,pure_entropy_qubitBasisKet] at h
  exact h
end EC2.Closed
