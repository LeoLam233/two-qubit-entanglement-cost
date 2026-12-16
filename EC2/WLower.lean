import EC2.WSpectrum
import EC2.WPure

/-!
# Lower bound for the entire concurrence roof

Each finite ensemble, with its actual number of columns, gives a symmetric
spin-flip matrix. After Takagi congruence its diagonal entries are controlled
by the ordered lengths by the elementary triangle inequality. No support,
nonzero-column or distinct-root assumptions occur.
-/
noncomputable section
open Matrix Finset
open scoped Matrix ComplexConjugate NNReal
set_option backward.isDefEq.respectTransparency false
namespace EC2.Wootters
open ConcurrenceReduction

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma column_sum_sq (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (k : ι) :
    ∑ i, ‖U i k‖^2 = 1 := by
  have hu : Uᴴ * U = 1 := hU.1
  have h := congrFun (congrFun hu k) k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Matrix.one_apply_eq, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_sum,
    Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

lemma norm_sum_lower (f : ι → ℂ) (i : ι) :
    2 * ‖f i‖ - (∑ j, ‖f j‖) ≤ ‖∑ j, f j‖ := by
  have ht := norm_sub_le (∑ j, f j) (∑ j ∈ univ.erase i, f j)
  have he : (∑ j, f j) - (∑ j ∈ univ.erase i, f j) = f i := by
    rw [← Finset.sum_erase_add _ f (mem_univ i)]
    abel
  rw [he] at ht
  linarith [norm_sum_le (univ.erase i) f,
    Finset.sum_erase_add _ (fun j => ‖f j‖) (mem_univ i)]

lemma diag_after_takagi (S U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (d : ι → ℝ) (hd : turn S U = diagonal (fun i => (d i : ℂ))) (i : ι) :
    S i i = ∑ j, (d j : ℂ) * conj (U i j)^2 := by
  have hu : U * Uᴴ = 1 := hU.2
  have hv : S = turn (diagonal (fun j => (d j : ℂ))) Uᴴ := by
    rw [← hd, ← turn_mul, hu]
    simp [turn]
  rw [hv]
  change (Uᴴᵀ * diagonal (fun j => (d j : ℂ)) * Uᴴ) i i = _
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    Complex.star_def]
  ring

lemma takagi_bound (S U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (d : ι → ℝ) (hd0 : ∀ i, 0 ≤ d i)
    (hd : turn S U = diagonal (fun i => (d i : ℂ))) (k : ι) :
    max 0 (2*d k - ∑ i, d i) ≤ ∑ i, ‖S i i‖ := by
  have he (i : ι) :
      2 * (d k * ‖U i k‖^2) - (∑ j, d j * ‖U i j‖^2) ≤ ‖S i i‖ := by
    rw [diag_after_takagi S U hU d hd i]
    have ha (j : ι) : ‖(d j:ℂ) * conj (U i j)^2‖ = d j * ‖U i j‖^2 := by
      rw [norm_mul,norm_pow,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hd0 j)]
    rw [← ha k,← Finset.sum_congr (rfl : (Finset.univ : Finset ι) = _) (fun j _ => ha j)]
    exact norm_sum_lower (fun j => (d j : ℂ) * conj (U i j)^2) k
  refine max_le (sum_nonneg (fun _ _ => norm_nonneg _)) ?_
  have h := sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => he i)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, column_sum_sq U hU, mul_one,
    Finset.sum_comm (f := fun i j => d j * ‖U i j‖^2)] at h
  simpa only [← Finset.mul_sum, column_sum_sq U hU, mul_one] using h

def columns (e : PEnsemble (Q × Q) ι) : Matrix (Fin 4) ι ℂ :=
  fun i k => (Real.sqrt (e.distr k : ℝ) : ℂ) * e.states k (twoQubitIndex i)

lemma columns_gram (e : PEnsemble (Q × Q) ι) :
    columns e * (columns e)ᴴ = (qubitHermitian (Ensemble.mix (Ensemble.toMEnsemble e))).mat := by
  ext i j
  change _ = (Ensemble.mix (Ensemble.toMEnsemble e)).m (twoQubitIndex i) (twoQubitIndex j)
  rw [Ensemble.mix_of, Matrix.mul_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  have hs : (Real.sqrt (e.distr k : ℝ) : ℂ)^2 = ((e.distr k : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (e.distr k).zero_le_coe
  rw [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul, Complex.star_def]
  change columns e i k * conj (columns e j k) =
    ((e.distr k : ℝ) : ℂ) * (e.states k (twoQubitIndex i) *
      conj (e.states k (twoQubitIndex j)))
  simp only [columns, map_mul, Complex.conj_ofReal]
  linear_combination e.states k (twoQubitIndex i) * conj (e.states k (twoQubitIndex j)) * hs

lemma columns_cost (e : PEnsemble (Q × Q) ι) (k : ι) :
    ‖pair (columns e) k k‖ = (e.distr k : ℝ) * (pureConcurrence (e.states k) : ℝ) := by
  rw [pair_diag]
  have he : columns e 0 k * columns e 3 k - columns e 1 k * columns e 2 k =
      ((e.distr k : ℝ) : ℂ) *
      (e.states k (0,0) * e.states k (1,1) - e.states k (0,1) * e.states k (1,0)) := by
    have hs : (Real.sqrt (e.distr k : ℝ) : ℂ)^2 = ((e.distr k : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt (e.distr k).zero_le_coe
    change ((Real.sqrt (e.distr k : ℝ) : ℂ) * e.states k (0,0)) *
        ((Real.sqrt (e.distr k : ℝ) : ℂ) * e.states k (1,1)) -
        ((Real.sqrt (e.distr k : ℝ) : ℂ) * e.states k (0,1)) *
        ((Real.sqrt (e.distr k : ℝ) : ℂ) * e.states k (1,0)) = _
    linear_combination (e.states k (0,0) * e.states k (1,1) -
      e.states k (0,1) * e.states k (1,0)) * hs
  rw [he, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (e.distr k).zero_le_coe]
  change ‖(-2:ℂ)‖ * _ = _ * (2 * ‖e.states k (0,0) * e.states k (1,1) - e.states k (0,1) * e.states k (1,0)‖)
  norm_num
  ring

theorem spectral_le_concurrence (ρ : MState (Q × Q)) :
    spectralConcurrence (qubitHermitian ρ) ≤ concurrence ρ := by
  have hnn : 0 ≤ spectralConcurrence (qubitHermitian ρ) := le_max_left _ _
  change (⟨_, hnn⟩ : ℝ≥0) ≤ convex_roof phaseConcurrence ρ
  apply le_convex_roof phaseConcurrence ρ
  intro n hn e he
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨U,hU,d,hd0,ho,hd⟩ := takagi _ (pair_symm (columns e))
  have hg := columns_gram e
  rw [he] at hg
  change spectralConcurrence (qubitHermitian ρ) ≤
    (Ensemble.pure_average_NNReal (phaseConcurrence ∘ KetUpToPhase.mk) e : ℝ)
  rw [formula_of_factor _ (H_nonneg ρ) (columns e) hg U hU d hd0 ho hd, pure_average_real]
  refine (takagi_bound _ U hU d hd0 hd 0).trans_eq ?_
  exact Finset.sum_congr rfl (fun i _ => columns_cost e i)

end EC2.Wootters
