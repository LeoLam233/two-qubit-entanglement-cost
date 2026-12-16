import EC2.HAtoms

/-! Endpoint kernels: a dimension-free L¹ majorant and its real-axis limit. -/
noncomputable section
open MeasureTheory Filter Set Topology
namespace EC2.Hanner

lemma first_one_posside {t : ℝ} (ht : 0 < t) (hne : t ≠ 1) :
    first 1 t < 0 := by
  have hl : |t-1| < t+1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have h := Real.log_lt_log (abs_pos.mpr (sub_ne_zero.mpr hne)) hl
  rw [Real.log_abs] at h
  rw [first,show (1:ℂ) = ((1:ℝ):ℂ) by simp, logAt_real, logAt_real,
    show -t-1 = -(t+1) by ring, Real.log_neg_eq_log]
  exact div_neg_of_neg_of_pos (sub_neg.mpr h) ht

lemma first_one_bound {t : ℝ} (ht : 0 < t) (hne : t ≠ 1) :
    |first 1 t| ≤ 2 / (|t-1| * t) := by
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hl := Real.log_le_sub_one_of_pos (div_pos (show 0 < t+1 by linarith) hp)
  rw [Real.log_div (by linarith) hp.ne',Real.log_abs] at hl
  rw [abs_of_neg (first_one_posside ht hne), first,
    show (1:ℂ) = ((1:ℝ):ℂ) by simp, logAt_real, logAt_real,
    show -t-1 = -(t+1) by ring, Real.log_neg_eq_log, ← neg_div, ← div_div]
  apply div_le_div_of_nonneg_right _ ht.le
  rw [neg_sub]
  refine hl.trans ?_
  rw [sub_le_iff_le_add]
  field_simp
  linarith [le_abs_self (t-1)]

lemma first_one_integrable : Integrable (first 1) := by
  apply even_tail (measurable_first 1) (first_even 1) (C := 4)
  · have hlo : IntegrableOn (first 1) (Icc 0 (1/2)) := by
      apply (integrableOn_const (s := Icc (0:ℝ) (1/2)) (C := (4:ℝ))
        (by simp)).mono' (measurable_first _).aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae
        (Measure.ae_ne volume (0:ℝ))] with t ht ht0
      have hp := lt_of_le_of_ne ht.1 ht0.symm
      have h := first_one_bound hp (by linarith [ht.2])
      rw [Real.norm_eq_abs]
      -- For t near zero, bound the numerator by 2t/(1−t).
      have ht' : 0 < 1-t := by linarith [ht.2]
      have hs := Real.log_le_sub_one_of_pos (div_pos (show 0 < t+1 by linarith) ht')
      rw [Real.log_div (by linarith) ht'.ne'] at hs
      rw [abs_of_neg (first_one_posside hp (by linarith)), first,
        show (1:ℂ) = ((1:ℝ):ℂ) by simp, logAt_real, logAt_real,
        show -t-1 = -(t+1) by ring, Real.log_neg_eq_log,
        show t-1 = -(1-t) by ring, Real.log_neg_eq_log, ← neg_div, neg_sub,
        div_le_iff₀ hp]
      refine hs.trans ?_
      rw [sub_le_iff_le_add, div_le_iff₀ ht']
      nlinarith [ht.2]
    have hhi : IntegrableOn (first 1) (Icc (1/2) 2) := by
      have h : IntervalIntegrable (fun t => logAt 1 t - logAt 1 (-t)) volume (1/2) 2 := by
        simp_rw [← logAt_neg_arg]
        exact (logAt_interval _ _ _).sub (logAt_interval _ _ _)
      unfold first
      simp only [div_eq_mul_inv]
      have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (1:ℝ)/2 ≤ 2)).mp h
      exact hi.mul_continuousOn (continuousOn_id.inv₀
        (fun t ht => by change t ≠ 0; linarith [ht.1])) isCompact_Icc
    exact (hlo.union hhi).mono_set (by
      intro x hx
      rcases le_total x (1/2) with h|h
      · exact Or.inl ⟨hx.1,h⟩
      · exact Or.inr ⟨h,hx.2⟩)
  · intro t ht
    have ht0 : 0 < t := by linarith
    refine (first_one_bound ht0 (by linarith)).trans ?_
    rw [abs_of_pos (show 0 < t-1 by linarith), ← div_eq_mul_inv]
    have hp : 0 < t-1 := by linarith
    field_simp
    linarith

def kappa := -(∫ t : ℝ, first 1 t)

lemma kappa_pos : 0 < kappa := by
  have h : ∀ᵐ t : ℝ, 0 < -first 1 t := by
    filter_upwards [Measure.ae_ne volume (0:ℝ),Measure.ae_ne volume (1:ℝ),
      Measure.ae_ne volume (-1:ℝ)] with t ht ht' ht''
    rcases lt_or_gt_of_ne ht with hn|hp
    · rw [← first_even 1 t]
      exact neg_pos.mpr (first_one_posside (by linarith) (mt neg_eq_iff_eq_neg.mp ht''))
    exact neg_pos.mpr (first_one_posside hp ht')
  rw [kappa,← integral_neg]
  apply (integral_pos_iff_support_of_nonneg_ae (h.mono fun _ hh => hh.le)
    first_one_integrable.neg).mpr
  have he : Function.support (fun t => -first 1 t) =ᵐ[volume] (univ : Set ℝ) := by
    filter_upwards [h] with t ht
    exact propext ⟨fun _ => trivial,fun _ => ht.ne'⟩
  rw [measure_congr he]
  simp

lemma first_bound_posside {z : ℂ} (hz : ‖z‖ = 1) {t : ℝ} (ht : 0 < t) (hne : t ≠ 1) :
    |first z t| ≤ |first 1 t| := by
  have hm : |t-1| ≤ ‖(t:ℂ)-z‖ := by
    simpa [hz,Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using
      abs_norm_sub_norm_le (t:ℂ) z
  have hp : |t-1| ≤ ‖(t:ℂ)+z‖ := by
    simpa [hz,Complex.norm_real,Real.norm_eq_abs, abs_of_pos ht] using
      abs_norm_sub_norm_le (t:ℂ) (-z)
  have h₀ := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hm' : ‖(t:ℂ)-z‖ ≤ t+1 := by
    simpa [hz,Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using norm_sub_le (t:ℂ) z
  have hp' : ‖(t:ℂ)+z‖ ≤ t+1 := by
    simpa [hz,Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using norm_add_le (t:ℂ) z
  have hl := Real.log_le_log h₀ hm
  have hr := Real.log_le_log h₀ hp
  rw [Real.log_abs] at hl hr
  rw [abs_of_neg (first_one_posside ht hne), first, first, logAt_neg z, logAt,
    show (1:ℂ) = ((1:ℝ):ℂ) by simp, logAt_real, logAt_real,
    show -t-1 = -(t+1) by ring, Real.log_neg_eq_log, abs_div, abs_of_pos ht, ← neg_div]
  apply div_le_div_of_nonneg_right _ ht.le
  exact abs_le.mpr ⟨by linarith [Real.log_le_log (h₀.trans_le hp) hp'],
    by linarith [Real.log_le_log (h₀.trans_le hm) hm']⟩

lemma first_bound {t : ℝ} (ht : t ≠ 0) (ht' : t ≠ 1) (ht'' : t ≠ -1)
    {z : ℂ} (hz : ‖z‖ = 1) : |first z t| ≤ |first 1 t| := by
  rcases lt_or_gt_of_ne ht with h|h
  · rw [← first_even z t, ← first_even 1 t]
    exact first_bound_posside hz (by linarith) (mt neg_eq_iff_eq_neg.mp ht'')
  exact first_bound_posside hz h ht'

lemma first_unit_integrable {z : ℂ} (hz : ‖z‖ = 1) : Integrable (first z) := by
  apply first_one_integrable.mono (measurable_first z).aestronglyMeasurable
  filter_upwards [Measure.ae_ne volume (0:ℝ),Measure.ae_ne volume (1:ℝ),
    Measure.ae_ne volume (-1:ℝ)] with t ht ht' ht''
  simpa [Real.norm_eq_abs] using first_bound ht ht' ht'' hz

end EC2.Hanner
