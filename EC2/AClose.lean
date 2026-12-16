import EC2.ADistance
import EC2.Measurements

/-!
Trace-distance estimates for truncating pure states and for mixing their
approximants. Only the unitary dual formula and finite Cauchy–Schwarz enter.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Matrix
open Matrix
namespace EC2.Operational

variable {a : Type} [Fintype a] [DecidableEq a]

lemma weight_dot (x : a → ℂ) : (vectorWeight x : ℂ) = star x ⬝ᵥ x := by
  simp [vectorWeight, dotProduct, Complex.normSq_eq_conj_mul_self]

lemma weight_unitary (U : Matrix.unitaryGroup a ℂ) (x : a → ℂ) :
    vectorWeight (U.val *ᵥ x) = vectorWeight x := by
  apply Complex.ofReal_injective
  rw [weight_dot, weight_dot, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, show U.valᴴ * U.val = 1 from U.2.1, Matrix.one_mulVec]

lemma traceNorm_outer_bound (x y : a → ℂ) :
    (Matrix.vecMulVec x (star y)).traceNorm ≤ Real.sqrt (vectorWeight x) *
      Real.sqrt (vectorWeight y) := by
  obtain ⟨U,hU⟩ := (dual_unitary (Matrix.vecMulVec x (star y))).1
  rw [← hU, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct]
  apply (Complex.re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, Pi.star_apply, norm_star]
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i => ‖(U.val *ᵥ x) i‖) (fun i => ‖y i‖)
  rw [← weight_unitary U x]
  simpa only [vectorWeight, Complex.normSq_eq_norm_sq] using h

theorem pure_distance (ψ φ : Ket a) :
    TrDistance (MState.pure ψ) (MState.pure φ) ≤
      Real.sqrt (vectorWeight (ψ.vec - φ.vec)) := by
  have he : (MState.pure ψ).m - (MState.pure φ).m =
      Matrix.vecMulVec (ψ.vec - φ.vec) (star ψ.vec) +
      Matrix.vecMulVec φ.vec (star (ψ.vec - φ.vec)) := by
    ext i j
    simp [MState.m, MState.pure, Matrix.vecMulVec_apply, Bra.eq_conj, Ket.apply]
    ring
  rw [TrDistance, he]
  have h := (Matrix.traceNorm_add_le _ _).trans (add_le_add
    (traceNorm_outer_bound (ψ.vec - φ.vec) ψ.vec) (traceNorm_outer_bound φ.vec (ψ.vec - φ.vec)))
  rw [show vectorWeight ψ.vec = 1 from ψ.normalized, show vectorWeight φ.vec = 1 from φ.normalized,
    Real.sqrt_one] at h
  linarith

variable {ι : Type} [Fintype ι]

theorem distance_mixture_le (p : ProbDistribution ι) (ψ φ : ι → Ket a) :
    TrDistance (Ensemble.mix (Ensemble.toMEnsemble (⟨ψ,p⟩ : PEnsemble a ι)))
      (Ensemble.mix (Ensemble.toMEnsemble (⟨φ,p⟩ : PEnsemble a ι))) ≤
        ∑ i, (p i : ℝ) * TrDistance (MState.pure (ψ i)) (MState.pure (φ i)) := by
  let X i := (MState.pure (ψ i)).m - (MState.pure (φ i)).m
  rw [TrDistance, Ensemble.mix_of, Ensemble.mix_of, ← Finset.sum_sub_distrib]
  change 1/2 * (∑ i, ((p i : ℝ) • (MState.pure (ψ i)).m -
    (p i : ℝ) • (MState.pure (φ i)).m)).traceNorm ≤ _
  simp_rw [← smul_sub]
  obtain ⟨U,hU⟩ := (dual_unitary (∑ i, (p i : ℝ) • X i)).1
  rw [← hU, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have ht : (U.val * X i).trace.re ≤ (X i).traceNorm :=
    (dual_unitary _).2 ⟨U,rfl⟩
  rw [TrDistance,← mul_assoc (p i : ℝ),mul_comm (p i :ℝ) (1/2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (p i).zero_le_coe)
    (by norm_num : (0:ℝ) ≤ 1/2)

lemma average_sqrt (p : ProbDistribution ι) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (∑ i, (p i : ℝ) * Real.sqrt (2 * d i)) ≤ Real.sqrt (2 * ∑ i, (p i : ℝ) * d i) := by
  have hp (i : ι) : 0 ≤ (p i : ℝ) := (p i).zero_le_coe
  have hq (i : ι) : 0 ≤ (p i : ℝ) * (2 * d i) := mul_nonneg (hp i)
    (mul_nonneg (by norm_num) (hd i))
  have h := Real.sum_sqrt_mul_sqrt_le Finset.univ hp hq
  have hf (i : ι) : Real.sqrt (p i : ℝ) * Real.sqrt ((p i : ℝ) * (2 * d i)) =
      (p i : ℝ) * Real.sqrt (2 * d i) := by
    rw [Real.sqrt_mul (hp i), ← mul_assoc, Real.mul_self_sqrt (hp i)]
  simp only [hf, p.normalized, Real.sqrt_one, one_mul] at h
  rw [Finset.mul_sum, show (∑ i, 2 * ((p i : ℝ) * d i)) =
      ∑ i, (p i : ℝ) * (2 * d i) by simp_rw [mul_left_comm (2:ℝ)]]
  exact h

end EC2.Operational
