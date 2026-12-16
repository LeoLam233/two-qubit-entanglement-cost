import EC2.RootStat
import EC2.WTakagi
import EC2.ConcurrenceSlice
import EC2.EntropyMatrixAlgebra
import QuantumInfo.ForMathlib.HermitianMat.Sqrt
import Mathlib.Analysis.Matrix.Order

/-!
# Concurrence singular values for arbitrary pure-state ensembles

The number of columns is unrelated to the physical dimension. The rectangular
characteristic-polynomial identity keeps multiplicities and the excess zero
roots at both ends. Thus both the largest root and their sum refer to the
same square root of the same physical spin flip as in the repository.
-/
noncomputable section
open Matrix Finset
open scoped Matrix ComplexConjugate
set_option backward.isDefEq.respectTransparency false
namespace EC2.Wootters
open ConcurrenceAlgebra ConcurrenceReduction

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

lemma J_transpose : spinFlipJᵀ = spinFlipJ := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma J_adj : spinFlipJᴴ = spinFlipJ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinFlipJ, Matrix.conjTranspose_apply]

def pair (Z : Matrix (Fin 4) ι ℂ) := Zᵀ * spinFlipJ * Z

lemma pair_symm (Z : Matrix (Fin 4) ι ℂ) : (pair Z)ᵀ = pair Z := by
  simp [pair, Matrix.transpose_mul, J_transpose, Matrix.mul_assoc]

lemma pair_mul (Z : Matrix (Fin 4) ι ℂ) (U : Matrix ι ι ℂ) :
    pair (Z * U) = turn (pair Z) U := by
  simp [pair, turn, Matrix.transpose_mul, Matrix.mul_assoc]

lemma pair_diag (Z : Matrix (Fin 4) ι ℂ) (i : ι) :
    pair Z i i = -2 * (Z 0 i * Z 3 i - Z 1 i * Z 2 i) := by
  simp [pair, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, spinFlipJ]
  ring

lemma gram_unitary {U : Matrix ι ι ℂ} (Z : Matrix κ ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) : (Z * U) * (Z * U)ᴴ = Z * Zᴴ := by
  have hu : U * Uᴴ = 1 := hU.2
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Z U, hu, Matrix.mul_one]

lemma charpoly_turn (S U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    ((turn S U)ᴴ * (turn S U)).charpoly = (Sᴴ * S).charpoly := by
  have hu : U * Uᴴ = 1 := hU.2
  have hut : Uᵀᴴ * Uᵀ = 1 := by
    rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul, hu, transpose_one]
  have he : (turn S U)ᴴ * (turn S U) = Uᴴ * (Sᴴ * S) * U := by
    simp only [turn, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀᴴ Uᵀ, hut, Matrix.one_mul]
  rw [he, charpoly_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul]

lemma H_nonneg (ρ : MState (Q × Q)) : 0 ≤ qubitHermitian ρ := by
  change 0 ≤ ρ.M.reindex qubitIndexEquiv.symm
  rw [HermitianMat.reindex_eq_conj]
  exact HermitianMat.conj_nonneg _ ρ.nonneg

def sandwich (H : HermitianMat (Fin 4) ℂ) :=
  (hermitianSpinFlip H).conj H.sqrt.mat

lemma spin_flip_mat (H : HermitianMat (Fin 4) ℂ) :
    (hermitianSpinFlip H).mat = spinFlipJ * H.matᵀ * spinFlipJ := by
  change spinFlipJ * H.matᵀ * spinFlipJᴴ = _
  rw [J_adj]

lemma sandwich_charpoly (H : HermitianMat (Fin 4) ℂ) (hH : 0 ≤ H) :
    (sandwich H).mat.charpoly = (H.mat * (hermitianSpinFlip H).mat).charpoly := by
  change (H.sqrt.mat * (hermitianSpinFlip H).mat * H.sqrt.matᴴ).charpoly = _
  rw [H.sqrt.H.eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, H.sqrt_sq hH]

lemma pair_gram (H : HermitianMat (Fin 4) ℂ)
    (Z : Matrix (Fin 4) ι ℂ) (hZ : Z * Zᴴ = H.mat) :
    (pair Z)ᴴ * pair Z = Zᴴ * (hermitianSpinFlip H).mat * Z := by
  rw [spin_flip_mat, ← hZ]
  simp only [pair, Matrix.conjTranspose_mul, Matrix.transpose_mul, J_adj,
    Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, Matrix.mul_assoc]

lemma raw_spectrum (H : HermitianMat (Fin 4) ℂ) (hH : 0 ≤ H)
    (Z : Matrix (Fin 4) ι ℂ) (hZ : Z * Zᴴ = H.mat)
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (d : ι → ℝ) (hd : turn (pair Z) U = diagonal (fun i => (d i : ℂ)))
    (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑ i, f ((sandwich H).H.eigenvalues i)) = ∑ i, f ((d i)^2) := by
  have he : (turn (pair Z) U)ᴴ * turn (pair Z) U =
      diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) := by
    rw [hd, diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext i
    simp [Complex.star_def, sq]
  rw [Entropy.sum_function_eigenvalues_eq_roots]
  change rootStat (sandwich H).mat.charpoly f = _
  rw [sandwich_charpoly H hH, ← hZ]
  -- The spin flip must stay attached to H, even when the first factor is expanded.
  rw [Matrix.mul_assoc, rootStat_swap _ _ f hf, ← pair_gram H Z hZ,
    ← charpoly_turn _ U hU, he, rootStat_diag]

/-- Equality for all spectral test functions vanishing at zero. -/
theorem root_spectrum (H : HermitianMat (Fin 4) ℂ) (hH : 0 ≤ H)
    (Z : Matrix (Fin 4) ι ℂ) (hZ : Z * Zᴴ = H.mat)
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (d : ι → ℝ) (hd0 : ∀ i, 0 ≤ d i)
    (hd : turn (pair Z) U = diagonal (fun i => (d i : ℂ)))
    (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑ i, f ((woottersRoot H).H.eigenvalues i)) = ∑ i, f (d i) := by
  change (∑ i, f (((sandwich H).cfc Real.sqrt).H.eigenvalues i)) = _
  obtain ⟨e,he⟩ := HermitianMat.cfc_eigenvalues Real.sqrt (sandwich H)
  rw [he]
  calc
    _ = ∑ i, (f ∘ Real.sqrt) ((sandwich H).H.eigenvalues i) :=
      Equiv.sum_comp e (fun i => f (Real.sqrt ((sandwich H).H.eigenvalues i)))
    _ = _ := by
      rw [raw_spectrum H hH Z hZ U hU d hd _ (by simp [hf])]
      simp [Function.comp_def, Real.sqrt_sq (hd0 _)]

open scoped Matrix.Norms.L2Operator in
lemma norm_lin_le (A : HermitianMat ι ℂ) (t : ℝ) (ht : 0 ≤ t) :
    ‖A.lin‖ ≤ t ↔ ∀ i, |A.H.eigenvalues i| ≤ t := by
  change ‖A.mat‖ ≤ t ↔ _
  conv_lhs =>
    rw [A.H.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  rw [pi_norm_le_iff_of_nonneg ht]
  simp [Function.comp_def, RCLike.ofReal_eq_complex_ofReal, Real.norm_eq_abs]

lemma sum_positive_excess_iff (x : ι → ℝ) (t : ℝ) :
    (∑ i, max 0 (|x i| - t)) = 0 ↔ ∀ i, |x i| ≤ t := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => le_max_left _ _)]
  simp [max_eq_left_iff, sub_nonpos]

/-- The numerical spectral formula, with the largest diagonal entry in the
first slot. This is an identity of the spectral side, before taking the roof. -/
theorem formula_of_factor {n : ℕ} [NeZero n]
    (H : HermitianMat (Fin 4) ℂ) (hH : 0 ≤ H)
    (Z : Matrix (Fin 4) (Fin n) ℂ) (hZ : Z * Zᴴ = H.mat)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (d : Fin n → ℝ) (hd0 : ∀ i, 0 ≤ d i) (ho : Antitone d)
    (hd : turn (pair Z) U = diagonal (fun i => (d i : ℂ))) :
    spectralConcurrence H = max 0 (2*d 0 - ∑ i, d i) := by
  let A := woottersRoot H
  have htr : A.trace = ∑ i, d i := by
    rw [← HermitianMat.sum_eigenvalues_eq_trace]
    exact root_spectrum H hH Z hZ U hU d hd0 hd id rfl
  have hle (t : ℝ) (ht : 0 ≤ t) : ‖A.lin‖ ≤ t ↔ ∀ i, |d i| ≤ t := by
    rw [norm_lin_le A t ht, ← sum_positive_excess_iff, ← sum_positive_excess_iff]
    exact iff_of_eq (congrArg (· = 0) (root_spectrum H hH Z hZ U hU d hd0 hd
      (fun x => max 0 (|x| - t)) (by simp [ht])))
  have hn : ‖A.lin‖ = d 0 := by
    refine le_antisymm ((hle _ (hd0 0)).mpr ?_) ?_
    · intro i
      rw [abs_of_nonneg (hd0 i)]
      exact ho (Fin.zero_le i)
    · have hm := (hle _ (norm_nonneg _)).mp le_rfl 0
      rwa [abs_of_nonneg (hd0 0)] at hm
  change max 0 (2 * ‖A.lin‖ - A.trace) = _
  rw [htr, hn]

end EC2.Wootters
