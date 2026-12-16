import EC2.ARank
import EC2.QuantumEntropy
import EC2.ConcurrenceSupport
import EC2.Measurements

/-!
Rank-to-entropy bound and conversion of the unnormalised leaves to an actual
Physlib ensemble. The logarithms are natural before the final division.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Matrix
open EC2.ConcurrenceReduction
namespace EC2.Operational

lemma entropy_tangent {D p : ℝ} (hD : 0 < D) (hp : 0 ≤ p) :
    Real.negMulLog p ≤ p * Real.log D + (if p ≠ 0 then D⁻¹ else 0) - p := by
  rcases hp.eq_or_lt with h|h
  · simp [← h]
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hD h))
  rw [Real.log_inv, Real.log_mul hD.ne' h.ne'] at hl
  have he : p * (D*p)⁻¹ = D⁻¹ := by field_simp
  rw [if_pos h.ne', Real.negMulLog_def]
  nlinarith [mul_le_mul_of_nonneg_left hl h.le]

theorem entropy_le_log_rank {a : Type} [Fintype a] [DecidableEq a] (ρ : MState a)
    {D : ℕ} (hD : 0 < D) (hρ : ρ.m.rank ≤ D) :
    entropyBits ρ ≤ Real.log D / Real.log 2 := by
  classical
  let p := ρ.M.H.eigenvalues
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hs : ∑ i, p i = 1 := (HermitianMat.sum_eigenvalues_eq_trace _).trans ρ.tr
  have hc : (∑ i, if p i ≠ 0 then (D : ℝ)⁻¹ else 0) ≤ 1 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun i => p i ≠ 0).card ≤ D := by
      rw [← Fintype.card_subtype]
      exact (spectralSupport_card ρ.M).trans_le hρ
    rw [← div_eq_mul_inv]
    exact (div_le_one hd).mpr (by exact_mod_cast hcard)
  rw [entropyBits, stateEntropy_eq_hermitianEntropy, hermitianEntropy, Entropy.entropy]
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    entropy_tangent hd (show 0 ≤ p i from ρ.eigenvalue_nonneg i))).trans ?_
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hs]
  linarith

variable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
  [Nonempty a] [Nonempty b]

theorem conditional_rank (Z : Matrix a b ℂ) (hZ : matrixWeight Z ≠ 0) :
    (MState.pure (conditionalKet (fun ij : a × b => Z ij.1 ij.2))).traceRight.m.rank ≤
      Z.rank := by
  rw [conditionalKet, dif_pos (matrixWeight_ne_zero_exists Z hZ),
    MState.m, normalize_gram_matrix Z hZ, HermitianMat.mat_smul]
  have he : (matrixWeight Z)⁻¹ • (gramHermitian Z).mat =
      (((matrixWeight Z)⁻¹ : ℝ) : ℂ) • (Z * Zᴴ) := by
    ext i j
    simp [gramHermitian, Complex.real_smul]
  rw [he, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero
    (by exact_mod_cast inv_ne_zero hZ))]
  exact Matrix.rank_mul_le_left _ _

theorem outer_mass {ι : Type} [Fintype ι] (ρ : MState (a × b)) (Z : ι → Matrix a b ℂ)
    (h : ρ.m = ∑ i, outer (Z i)) : ∑ i, matrixWeight (Z i) = 1 := by
  have ht := ρ.tr
  rw [HermitianMat.trace_eq_re_trace] at ht
  change ρ.m.trace.re = 1 at ht
  rw [h, Matrix.trace_sum, Complex.re_sum] at ht
  simpa [outer, Matrix.trace, Matrix.diag, Complex.mul_conj, Complex.re_sum,
    matrixWeight] using ht

theorem RankDecomp.formation {ρ : MState (a × b)} {D : ℕ}
    (h : RankDecomp D ρ.m) (hD : 0 < D) :
    formationBits ρ ≤ Real.log D / Real.log 2 := by
  obtain ⟨ι,fi,Z,hZ,hρ⟩ := h
  let v (i : ι) (p : a × b) := Z i p.1 p.2
  let e : PEnsemble (a × b) ι := ⟨fun i => conditionalKet (v i),
    ProbDistribution.mk' (fun i => matrixWeight (Z i)) (fun _ => matrixWeight_nonneg _)
      (outer_mass ρ Z hρ)⟩
  have hm : Ensemble.mix (Ensemble.toMEnsemble e) = ρ := by
    apply MState.ext_m
    ext x y
    rw [Ensemble.mix_of, hρ, Matrix.sum_apply, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.smul_apply, Complex.real_smul]
    exact weighted_conditionalKet_entry (v i) x y
  have hl := formationBits_le_pure_average e
  rw [hm] at hl
  apply hl.trans
  calc
    _ ≤ ∑ i, matrixWeight (Z i) * (Real.log D / Real.log 2) := by
      apply Finset.sum_le_sum
      intro i _
      change matrixWeight (Z i) * entropyBits (MState.pure (conditionalKet (v i))).traceRight ≤ _
      by_cases hz : matrixWeight (Z i) = 0
      · simp only [hz, zero_mul, le_refl]
      exact mul_le_mul_of_nonneg_left
        (entropy_le_log_rank _ hD ((conditional_rank _ hz).trans (hZ i)))
        (matrixWeight_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, outer_mass ρ Z hρ, one_mul]

theorem FiniteLOCC.formation_le_bells {k a b : ℕ} [NeZero a] [NeZero b]
    {Y : MState (Fin a × Fin b)} (h : FiniteLOCC (bellPairs k).m Y.m) :
    formationBits Y ≤ (k : ℝ) := by
  apply (h.bell_rank.formation (by positivity)).trans_eq
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_div_cancel_right₀]
  exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

end EC2.Operational
