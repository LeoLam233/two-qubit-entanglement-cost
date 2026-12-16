import EC2.HFubini

/-!
Projection formula. The slope strip increases to the full real line. At a
non-resonant offset the endpoint limit counts exactly the reciprocals
inside that offset. The exceptional offsets form a finite null set.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set Topology Matrix
open scoped Matrix
namespace EC2.Hanner

def step (x : ℝ) : ℝ → ℝ := Set.indicator (Ioi |x|) (fun _ => 4 * kappa)

lemma step_arc (x u : ℝ) (hu : 0 ≤ u) (h : u ≠ x) (h' : u ≠ -x) :
    2 * arc ((x-u:ℝ):ℂ) - 2 * arc ((x-(-u):ℝ):ℂ) = step x u := by
  rw [arc_real (sub_ne_zero.mpr h.symm),arc_real (show x-(-u) ≠ 0 from fun he => h' (by linarith))]
  simp only [step,Set.indicator,Set.mem_Ioi,abs_lt]
  split_ifs <;> ring_nf <;> grind

lemma step_integrable (x s : ℝ) : IntegrableOn (step x) (Ioc 0 s) := by
  unfold step
  exact (integrableOn_const (by simp)).indicator measurableSet_Ioi

lemma step_integral (x s : ℝ) :
    (∫ u in Ioc 0 s, step x u) = 4*kappa * max (s-|x|) 0 := by
  rw [step, setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, sup_eq_right.mpr (abs_nonneg _),
    setIntegral_const,Real.volume_real_Ioc,smul_eq_mul,mul_comm]

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] {A B : Mat n}

lemma det_shift_ne (h : A.IsHermitian) (hu : IsUnit A) (u : ℝ)
    (he : ∀ i, u ≠ (h.eigenvalues i)⁻¹) : (1-u • A).det ≠ 0 := by
  have hs := hermitian_factors h hu u 0
  rw [zero_smul,sub_zero] at hs
  rw [hs]
  refine mul_ne_zero ((Matrix.isUnit_iff_isUnit_det _).mp hu.neg).ne_zero
    (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
  exact sub_ne_zero.mpr (Ne.symm (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (he i).symm)))

lemma endpoint_limit (h : Regular A B) (u : ℝ) (he : ∀ i, u ≠ (h.1.eigenvalues i)⁻¹) :
    Tendsto (fun k => endpoint A B (radius k) u) atTop
      (𝓝 (∑ i, 2 * arc ((((h.1.eigenvalues i)⁻¹-u):ℝ):ℂ))) := by
  rw [← Finset.mul_sum,← jump_formula (hermitian_factors h.1 h.left u) h.left]
  exact h.endpoints _ (det_shift_ne h.1 h.left _ he)

lemma endPair_limit (h : Regular A B) (s : ℝ) :
    ∀ᵐ u ∂volume.restrict (Ioc 0 s),
      Tendsto (fun k => endPair A B (radius k) u) atTop
        (𝓝 (∑ i, step ((h.1.eigenvalues i)⁻¹) u)) := by
  let x i := (h.1.eigenvalues i)⁻¹
  have hn : ∀ᵐ u : ℝ, ∀ i, u ≠ x i ∧ u ≠ -x i := by
    rw [ae_all_iff]
    exact fun _ => (Measure.ae_ne volume _).and (Measure.ae_ne volume _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hn] with u hu he
  have h1 : ∀ i, u ≠ x i := fun i => (he i).1
  have h2 : ∀ i, -u ≠ x i := fun i => mt neg_eq_iff_eq_neg.mp (he i).2
  have ht := (endpoint_limit h u h1).sub (endpoint_limit h (-u) h2)
  rw [← Finset.sum_sub_distrib] at ht
  have hsum : (∑ i, (2 * arc ((x i-u:ℝ):ℂ) - 2 * arc ((x i-(-u):ℝ):ℂ))) =
      ∑ i, step (x i) u := Finset.sum_congr rfl (fun i _ => step_arc _ _ hu.1.le (he i).1 (he i).2)
  rw [← show (∑ i, (2 * arc ((x i-u:ℝ):ℂ) - 2 * arc ((x i-(-u):ℝ):ℂ))) =
      ∑ i, step ((h.1.eigenvalues i)⁻¹) u from hsum]
  exact ht

def profile {A : Mat n} (h : A.IsHermitian) (s : ℝ) :=
  ∑ i, 4*kappa * max (s - |(h.eigenvalues i)⁻¹|) 0

lemma strip_limit (h : Regular A B) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun k => ∫ c in -radius k..radius k, both (c • A+B) (s • A)) atTop
      (𝓝 (profile h.1 s)) := by
  simp_rw [both_strip h, intervalIntegral.integral_of_le hs]
  have he : profile h.1 s = ∫ u in Ioc 0 s, ∑ i, step ((h.1.eigenvalues i)⁻¹) u := by
    rw [integral_finsetSum _ (fun i _ => step_integrable _ _)]
    simp only [step_integral, profile]
  rw [he]
  refine tendsto_integral_of_dominated_convergence
    (fun _ => 4 * (Fintype.card n * arcBound)) ?_ (integrableOn_const (by simp)) ?_
    (endPair_limit h s)
  · intro k
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mp
      (endPair_interval h _ _)).aestronglyMeasurable
  · exact fun _ => Eventually.of_forall fun _ => endPair_bound h _ _

theorem slope_projection (h : Regular A B) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun c : ℝ => both (c • A+B) (s • A)) ∧
    (∫ c : ℝ, both (c • A+B) (s • A)) = profile h.1 s := by
  let f (c : ℝ) := both (c • A+B) (s • A)
  have he (c : ℝ) : ‖f c‖ = f c := by
    rw [Real.norm_eq_abs,abs_of_nonneg (both_nonneg (h.line c) (h.line_herm c) _)]
  have hi (k : ℕ) : IntegrableOn f (Ioc (-radius k) (radius k)) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_le_self (radius_pos k).le)]
    exact (cap_interval h _ _).add (cap_interval h _ _)
  have ha : Tendsto (fun k => -radius k) atTop atBot := tendsto_neg_atTop_atBot.comp radius_limit
  have hf : Integrable f := by
    apply integrable_of_intervalIntegral_norm_tendsto (profile h.1 s) hi ha radius_limit
    simp only [he]
    exact strip_limit h hs
  exact ⟨hf,tendsto_nhds_unique (intervalIntegral_tendsto_integral hf ha radius_limit)
    (strip_limit h hs)⟩

end EC2.Hanner
