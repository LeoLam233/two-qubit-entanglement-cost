import EC2.Wootters

/-!
A second public statement of Wootters' formula in exactly the ordering
and the (generally non-Hermitian) product convention of the manuscript.
The characteristic polynomial includes all four roots with multiplicity.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped Matrix ComplexConjugate
namespace EC2
open Wootters ConcurrenceReduction ConcurrenceAlgebra

def physicalFlip (ρ : MState (Q × Q)) :=
  spinFlipJ * (twoQubitMatrix ρ).map (starRingEnd ℂ) * spinFlipJ

lemma physicalFlip_eq (ρ : MState (Q × Q)) :
    physicalFlip ρ = (hermitianSpinFlip (qubitHermitian ρ)).mat := by
  rw [spin_flip_mat,physicalFlip]
  have he : (twoQubitMatrix ρ).map (starRingEnd ℂ) = (qubitHermitian ρ).matᵀ := by
    ext i j
    exact congrArg (fun M => M j i) (qubitHermitian ρ).H.eq
  rw [he]

theorem ordered_wootters (ρ : MState (Q × Q)) :
    ∃ d : Fin 4 → ℝ, (∀ i, 0 ≤ d i) ∧ Antitone d ∧
      (twoQubitMatrix ρ * physicalFlip ρ).charpoly =
        ∏ i, (Polynomial.X - Polynomial.C ((d i:ℂ)^2)) ∧
      concurrence ρ = max 0 (d 0 - d 1 - d 2 - d 3) ∧
      formationBits ρ = Entropy.wBits (max 0 (d 0 - d 1 - d 2 - d 3)) := by
  let H := qubitHermitian ρ
  let Z := H.sqrt.mat
  have hz : Z * Zᴴ = H.mat := by rw [show Zᴴ = Z from H.sqrt.H.eq];exact H.sqrt_sq (H_nonneg ρ)
  obtain ⟨U,hU,d,hd,ho,he⟩ := takagi (pair Z) (pair_symm Z)
  have hc : concurrence ρ = max 0 (d 0 - d 1 - d 2 - d 3) := by
    rw [wootters_spectral,formula_of_factor H (H_nonneg ρ) Z hz U hU d hd ho he,
      Fin.sum_univ_four]
    congr 1
    ring
  refine ⟨d,hd,ho,?_,hc,by rw [wootters_formation,hc]⟩
  rw [physicalFlip_eq]
  change (H.mat * (hermitianSpinFlip H).mat).charpoly = _
  rw [← hz,Matrix.mul_assoc,Matrix.charpoly_mul_comm,← pair_gram H Z hz,
    ← charpoly_turn _ U hU,he,diagonal_conjTranspose,diagonal_mul_diagonal,Matrix.charpoly_diagonal]
  simp [Complex.star_def, sq]

end EC2
