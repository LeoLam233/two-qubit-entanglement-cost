import EC2.ConsequencesLOCC

/-! Physlib proves the trace duality theorem using the classical index
decision procedure. Transport it to any supplied decision procedure. -/
noncomputable section
open Matrix
open scoped Matrix
namespace EC2

variable {d : Type} [Fintype d] [dec : DecidableEq d]

include dec in
lemma dual_unitary (X : Matrix d d ℂ) :
    IsGreatest {x : ℝ | ∃ U : unitaryGroup d ℂ, (U.val * X).trace.re = x} X.traceNorm := by
  have hd : dec = (fun i j => Classical.propDecidable (i = j)) := Subsingleton.elim _ _
  subst dec
  classical
  exact Matrix.traceNorm_eq_max_re_tr_U X

lemma unitary_traceNorm (X : Matrix d d ℂ) (U : unitaryGroup d ℂ) :
    (U.val * X * U.valᴴ).traceNorm = X.traceNorm := by
  have hd : dec = (fun i j => Classical.propDecidable (i = j)) := Subsingleton.elim _ _
  subst dec
  classical
  exact Matrix.traceNorm_unitary_conj (U := U)

lemma distance_trace (ρ σ : MState d) :
    TrDistance ρ σ = 1/2 * ((ρ.M - σ.M).cfc abs).trace := by
  have hd : dec = (fun i j => Classical.propDecidable (i = j)) := Subsingleton.elim _ _
  subst dec
  classical
  rw [TrDistance.eq_abs_eigenvalues, HermitianMat.trace_cfc_eq]
  rfl

lemma distance_nonneg (ρ σ : MState d) : 0 ≤ TrDistance ρ σ :=
  mul_nonneg (by norm_num) (Matrix.traceNorm_nonneg _)

lemma distance_le_one (ρ σ : MState d) : TrDistance ρ σ ≤ 1 := by
  have hd : dec = (fun i j => Classical.propDecidable (i = j)) := Subsingleton.elim _ _
  subst dec
  exact TrDistance.le_one ρ σ

lemma distance_symm (ρ σ : MState d) : TrDistance ρ σ = TrDistance σ ρ := by
  unfold TrDistance
  rw [← Matrix.traceNorm_neg,neg_sub]

end EC2
