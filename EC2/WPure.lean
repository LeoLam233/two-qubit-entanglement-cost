import EC2.WScalar
import EC2.BasisTransport
import EC2.ConcurrenceEnsemble
import EC2.ConvexRoofFormation

/-!
# The pure-state formula and the easy direction for arbitrary mixed states

Only the determinant of a two-dimensional reduced density matrix is used.
The lower bound for every pure ensemble follows by Jensen in bits.
-/
noncomputable section
open scoped BigOperators Matrix ComplexConjugate
set_option backward.isDefEq.respectTransparency false
namespace EC2.Wootters

theorem pure_marginal_gram {a b : Type} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (ψ : Ket (a × b)) :
    (MState.pure ψ).traceRight.m = coefficientMatrix ψ * (coefficientMatrix ψ)ᴴ := by
  have h := gramState_matrix (coefficientMatrix ψ) (coefficientMatrix_weight ψ)
  simpa only [gramState, ketOfMatrix_coefficientMatrix] using h

def largeRoot (c : ℝ) := (1 + Real.sqrt (1 - c^2))/2

theorem roots_of_trace_det (x y c : ℝ) (ht : x + y = 1)
    (hd : 4 * (x*y) = c^2) :
    (largeRoot c = x ∧ 1 - largeRoot c = y) ∨
    (largeRoot c = y ∧ 1 - largeRoot c = x) := by
  have he : 1 - c^2 = (x-y)^2 := by
    nlinarith [congrArg (fun s : ℝ => s^2) ht]
  rw [largeRoot, he, Real.sqrt_sq_eq_abs]
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    left; constructor <;> linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    right; constructor <;> linarith

theorem pure_roots (ψ : Ket (Q × Q)) :
    let p := (MState.pure ψ).traceRight.M.H.eigenvalues
    let c := (pureConcurrence ψ : ℝ)
    (largeRoot c = p 0 ∧ 1 - largeRoot c = p 1) ∨
    (largeRoot c = p 1 ∧ 1 - largeRoot c = p 0) := by
  let ρ := (MState.pure ψ).traceRight
  have ht : ρ.M.H.eigenvalues 0 + ρ.M.H.eigenvalues 1 = 1 := by
    rw [← Fin.sum_univ_two ρ.M.H.eigenvalues, HermitianMat.sum_eigenvalues_eq_trace]
    exact ρ.tr
  have hdet := ρ.M.H.det_eq_prod_eigenvalues
  rw [Fin.prod_univ_two] at hdet
  change ρ.m.det = _ at hdet
  rw [show ρ.m = _ from pure_marginal_gram ψ, Matrix.det_mul, Matrix.det_conjTranspose,
    Complex.star_def, Complex.mul_conj,RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul] at hdet
  have hd := Complex.ofReal_injective hdet
  apply roots_of_trace_det _ _ _ ht
  rw [← hd, Complex.normSq_eq_norm_sq, Matrix.det_fin_two]
  change 4 * ‖ψ (0,0) * ψ (1,1) - ψ (0,1) * ψ (1,0)‖ ^ 2 =
    (2 * ‖ψ (0,0) * ψ (1,1) - ψ (0,1) * ψ (1,0)‖)^2
  ring

theorem entropy_pure (ψ : Ket (Q × Q)) :
    entropyBits (MState.pure ψ).traceRight = Entropy.wBits (pureConcurrence ψ) := by
  rw [entropyBits, stateEntropy_eq_hermitianEntropy, hermitianEntropy, Entropy.entropy,
    Fin.sum_univ_two, Entropy.wBits, Entropy.wNats,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  change _ = (Real.negMulLog (largeRoot (pureConcurrence ψ)) +
    Real.negMulLog (1 - largeRoot (pureConcurrence ψ))) / _
  rcases pure_roots ψ with ⟨h,h'⟩ | ⟨h,h'⟩
  · rw [h', h]
  · rw [h', h, add_comm]

theorem mixed_lower (ρ : MState (Q × Q)) :
    Entropy.wBits (concurrence ρ) ≤ formationBits ρ := by
  have hc : concurrence ρ ∈ Set.Icc (0:ℝ) 1 := ⟨concurrence_nonneg _, concurrence_le_one _⟩
  apply formationBits_lower_bound_over_pure_ensembles ρ _
    (div_nonneg (Entropy.wNats_nonneg hc) (Real.log_nonneg (by norm_num)))
  intro n _ e he
  let c : Fin n → ℝ := fun i => (pureConcurrence (e.states i) : ℝ)
  let p : Fin n → ℝ := fun i => (e.distr i : ℝ)
  have hp (i) (_ : i ∈ (Finset.univ : Finset (Fin n))) : 0 ≤ p i :=
    (e.distr i).zero_le_coe
  have hs : ∑ i, p i = 1 := e.distr.normalized
  have hv (i) (_ : i ∈ (Finset.univ : Finset (Fin n))) : c i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(pureConcurrence (e.states i)).2, pureConcurrence_le_one _⟩
  have ha : ∑ i, p i * c i ∈ Set.Icc (0 : ℝ) 1 := (convex_Icc (0:ℝ) 1).sum_mem hp hs hv
  have hroof : concurrence ρ ≤ ∑ i, p i * c i := by
    rw [← he]
    exact convex_roof_le_any_ensemble phaseConcurrence e
  refine (Entropy.wBits_monotoneOn hc ha hroof).trans ?_
  simp_rw [entropy_pure]
  exact Entropy.wBits_convexOn.map_sum_le hp hs hv

/-- Any ensemble at the common concurrence achieves the lower bound.
Zero-weight columns are intentionally exempt. -/
theorem formation_of_common {ι : Type} [Fintype ι] (ρ : MState (Q × Q))
    (e : PEnsemble (Q × Q) ι) (he : Ensemble.mix (Ensemble.toMEnsemble e) = ρ)
    (hc : ∀ i, (e.distr i : ℝ) ≠ 0 → (pureConcurrence (e.states i) : ℝ) = concurrence ρ) :
    formationBits ρ = Entropy.wBits (concurrence ρ) := by
  refine le_antisymm ?_ (mixed_lower ρ)
  have h := formationBits_le_pure_average e
  rw [he] at h
  apply h.trans_eq
  calc
    _ = ∑ i, (e.distr i : ℝ) * Entropy.wBits (concurrence ρ) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hz : (e.distr i : ℝ) = 0
      · rw [hz, zero_mul, zero_mul]
      · rw [entropy_pure, hc i hz]
    _ = _ := by rw [← Finset.sum_mul, e.distr.normalized, one_mul]

end EC2.Wootters
