import EC2.ClosedCore

/-! The real-state spectral observation in (22), separately from the
Hadamard/zero-determinant ensemble argument for the zero face. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped Matrix ComplexConjugate
namespace EC2.Closed
open ConcurrenceAlgebra ConcurrenceReduction Wootters

def signedSpin (ρ : MState (Q × Q)) : HermitianMat (Fin 4) ℂ :=
  HermitianMat.conj (qubitHermitian ρ).sqrt.mat (⟨spinFlipJ,J_adj⟩ : HermitianMat (Fin 4) ℂ)

lemma signedSpin_mat (ρ : MState (Q × Q)) :
    (signedSpin ρ).mat = (qubitHermitian ρ).sqrt.mat * spinFlipJ * (qubitHermitian ρ).sqrt.mat := by
  change (qubitHermitian ρ).sqrt.mat * spinFlipJ * (qubitHermitian ρ).sqrt.matᴴ = _
  rw [(qubitHermitian ρ).sqrt.H.eq]

theorem real_state_root (ρ : MState (Q × Q))
    (hr : ∀ i j, (twoQubitMatrix ρ i j).im = 0) :
    woottersRoot (qubitHermitian ρ) = (signedSpin ρ).cfc abs := by
  let H := qubitHermitian ρ
  have hreal : H.matᵀ = H.mat := by
    ext i j
    have hh := congrArg (fun M => M i j) H.H.eq
    change conj (twoQubitMatrix ρ j i) = twoQubitMatrix ρ i j at hh
    change twoQubitMatrix ρ j i = twoQubitMatrix ρ i j
    rw [← hh]
    apply Complex.ext <;> simp [hr]
  have he : sandwich H = (signedSpin ρ).cfc (fun t => t*t) := by
    ext1
    rw [HermitianMat.mat_cfc_mul_apply _ (fun t => t) (fun t => t), HermitianMat.cfc_id',signedSpin_mat]
    change H.sqrt.mat * (hermitianSpinFlip H).mat * H.sqrt.matᴴ =
      (H.sqrt.mat * spinFlipJ * H.sqrt.mat) * (H.sqrt.mat * spinFlipJ * H.sqrt.mat)
    rw [spin_flip_mat,hreal,H.sqrt.H.eq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc H.sqrt.mat H.sqrt.mat, H.sqrt_sq (H_nonneg ρ)]
  change (sandwich H).cfc Real.sqrt = _
  rw [he,← HermitianMat.cfc_comp]
  congr 1
  funext t
  exact Real.sqrt_mul_self_eq_abs t

theorem signed_trace (ρ : MState (Q × Q)) :
    ((signedSpin ρ).trace : ℂ) = (twoQubitMatrix ρ * spinFlipJ).trace := by
  rw [show ((signedSpin ρ).trace : ℂ) = (signedSpin ρ).mat.trace from
    HermitianMat.trace_eq_trace_rc (signedSpin ρ), signedSpin_mat,Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, (qubitHermitian ρ).sqrt_sq (H_nonneg ρ)]
  rfl

/-- The real-state concurrence formula and trace bound. No antidiagonal
zero is assumed: it is the subsequent specialization of the inequality. -/
theorem real_state_concurrence (ρ : MState (Q × Q))
    (hr : ∀ i j, (twoQubitMatrix ρ i j).im = 0) :
    let μ := (signedSpin ρ).H.eigenvalues
    (∃ i, (∀ j, |μ j| ≤ |μ i|) ∧
      concurrence ρ = max 0 (2 * |μ i| - ∑ j, |μ j|)) ∧
    concurrence ρ ≤ ‖(twoQubitMatrix ρ * spinFlipJ).trace‖ := by
  let S := signedSpin ρ
  let μ := S.H.eigenvalues
  let A := S.cfc abs
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => |μ j|) Finset.univ_nonempty
  obtain ⟨e,he⟩ := HermitianMat.cfc_eigenvalues abs S
  have htr : A.trace = ∑ j, |μ j| := by
    rw [← HermitianMat.sum_eigenvalues_eq_trace]
    unfold A
    rw [he]
    exact Equiv.sum_comp e (fun j => |μ j|)
  have heq : ‖A.lin‖ = |μ i| := by
    apply le_antisymm
    · rw [norm_lin_le A _ (abs_nonneg _)]
      intro j
      unfold A
      rw [he]
      change abs (abs (μ (e j))) ≤ |μ i|
      rw [abs_abs]
      exact hi _ (Finset.mem_univ _)
    · have h := (norm_lin_le A _ (norm_nonneg A.lin)).mp le_rfl (e.symm i)
      unfold A at h
      rw [he] at h
      change abs (abs (μ (e (e.symm i)))) ≤ _ at h
      rw [abs_abs,Equiv.apply_symm_apply] at h
      exact h
  have hc : concurrence ρ = max 0 (2 * |μ i| - ∑ j, |μ j|) := by
    rw [wootters_spectral,spectralConcurrence,real_state_root ρ hr,heq,htr]
  refine ⟨⟨i,fun j => hi j (Finset.mem_univ _),hc⟩,?_⟩
  rw [hc,← signed_trace,← HermitianMat.sum_eigenvalues_eq_trace]
  apply max_le (norm_nonneg _)
  have hh := norm_sum_lower (fun j => (μ j : ℂ)) i
  simp only [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] at hh
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact hh

end EC2.Closed
