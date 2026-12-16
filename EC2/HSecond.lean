import EC2.HFirst

/-!
For a real zero the centred logarithmic second difference integrates to
zero. Moving the zero off the real line adds a nonnegative term proportional
to its imaginary height. No value of this proportionality constant is needed.
-/
noncomputable section
open intervalIntegral MeasureTheory Filter Set Topology
namespace EC2.Hanner

lemma second_tail {z : ℂ} (hz : ‖z‖ = 1) {t : ℝ} (ht : 2 < t) :
    |second z t| ≤ 2 * (t^2)⁻¹ := by
  have hp : 0 < t := by linarith
  have hm : (t:ℂ) - z ≠ 0 := sub_ne_zero.mpr (fun h => by
    have h' := congrArg norm h
    rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp] at h'
    linarith)
  have hn : (t:ℂ) + z ≠ 0 := by
    rw [← sub_neg_eq_add]
    apply sub_ne_zero.mpr
    intro h
    have h' := congrArg norm h
    rw [norm_neg, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp] at h'
    linarith
  let w := (z/(t:ℂ))^2
  have hw : ‖w‖ = (t^2)⁻¹ := by
    simp [w,norm_div,hz,Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  have hsmall : ‖w‖ ≤ 1/2 := by
    rw [hw,inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  have h := small_log hsmall
  rw [hw,show 1-w = ((t:ℂ)-z)*((t:ℂ)+z)/(t:ℂ)^2 by
    have hh : (t:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    unfold w; field_simp; ring, norm_div,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hp,Real.log_div (mul_ne_zero (norm_ne_zero_iff.mpr hm)
      (norm_ne_zero_iff.mpr hn)) (by positivity),Real.log_mul (norm_ne_zero_iff.mpr hm)
      (norm_ne_zero_iff.mpr hn),Real.log_pow] at h
  rw [second,logAt_neg,logAt]
  simpa using h

lemma second_unit_integrable {z : ℂ} (hz : ‖z‖ = 1) : Integrable (second z) := by
  apply even_tail (measurable_second _) (second_even _) _ (fun _ => second_tail hz)
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0:ℝ) ≤ 2)).mp
  unfold second
  simp only [← logAt_neg_arg]
  exact (((logAt_interval z 0 2).add (logAt_interval (-z) 0 2)).sub
    (intervalIntegrable_log'.const_mul 2))

lemma first_one_tail {t : ℝ} (ht : 2 < t) : |first 1 t| ≤ 4 * (t^2)⁻¹ := by
  have ht0 : 0 < t := by linarith
  refine (first_one_bound ht0 (by linarith)).trans ?_
  rw [abs_of_pos (show 0 < t-1 by linarith), ← div_eq_mul_inv]
  have hp : 0 < t-1 := by linarith
  field_simp
  linarith

lemma real_cut {t : ℝ} (ht : 2 < t) :
    (∫ x in -t..t, second 1 x) = 2*t*(second 1 t - first 1 t) := by
  have hm : IntervalIntegrable (fun x => Real.log (x-1)) volume (-t) t :=
    by simpa using (intervalIntegrable_log' (a := -t-1) (b := t-1)).comp_sub_right 1
  have hp : IntervalIntegrable (fun x => Real.log (x+1)) volume (-t) t :=
    by simpa using (intervalIntegrable_log' (a := -t+1) (b := t+1)).comp_add_right 1
  have he (x : ℝ) : second 1 x = Real.log (x-1) + Real.log (x+1) - 2*Real.log x := by
    rw [second,show (1:ℂ) = ((1:ℝ):ℂ) by simp, logAt_real, logAt_real,
      show -x-1 = -(x+1) by ring,Real.log_neg_eq_log]
  have hf (x : ℝ) : first 1 x = (Real.log (x-1) - Real.log (x+1))/x := by
    rw [first,show (1:ℂ) = ((1:ℝ):ℂ) by simp, logAt_real, logAt_real,
      show -x-1 = -(x+1) by ring,Real.log_neg_eq_log]
  simp only [he,hf]
  rw [intervalIntegral.integral_sub (hm.add hp) (intervalIntegrable_log'.const_mul _),
    intervalIntegral.integral_add hm hp,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right,intervalIntegral.integral_comp_add_right,
    integral_log,integral_log,integral_log,show -t-1 = -(t+1) by ring,
    show -t+1 = -(t-1) by ring,Real.log_neg_eq_log,Real.log_neg_eq_log,Real.log_neg_eq_log]
  have h : 0 < t := by linarith
  field_simp
  ring

lemma second_one_integral : (∫ x : ℝ, second 1 x) = 0 := by
  have ht : Tendsto (fun t : ℝ => ∫ x in -t..t, second 1 x) atTop
      (𝓝 (∫ x : ℝ, second 1 x)) :=
    intervalIntegral_tendsto_integral (second_unit_integrable norm_one)
      tendsto_neg_atTop_atBot tendsto_id
  apply tendsto_nhds_unique ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop tendsto_id (a := (12:ℝ)))
  filter_upwards [eventually_gt_atTop (2:ℝ)] with t h
  have hp : 0 < t := by linarith
  rw [sub_zero,real_cut h,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*t)]
  calc
    _ ≤ 2*t*(2*(t^2)⁻¹ + 4*(t^2)⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (abs_sub _ _).trans (add_le_add (second_tail norm_one h) (first_one_tail h))
    _ = 12/t := by field_simp; ring

theorem second_real (x : ℝ) : Integrable (second (x:ℂ)) ∧
    (∫ t, second (x:ℂ) t) = 0 ∧
    (∫ t, |second (x:ℂ) t|) = |x| * ∫ t, |second 1 t| := by
  have aux (r : ℝ) (hr : 0 < r) : Integrable (second (r:ℂ)) ∧
      (∫ t, second (r:ℂ) t) = 0 ∧
      (∫ t, |second (r:ℂ) t|) = |r| * ∫ t, |second 1 t| := by
    have h := second_scale hr 1
    rw [mul_one] at h
    change second (r:ℂ) =ᵐ[volume] (fun t => second 1 (t/r)) at h
    refine ⟨((second_unit_integrable norm_one).comp_div hr.ne').congr h.symm,?_,?_⟩
    · rw [integral_congr_ae h,Measure.integral_comp_div,second_one_integral,smul_zero]
    · rw [integral_congr_ae (h.mono fun t ht => congrArg abs ht)]
      exact Measure.integral_comp_div (fun t => |second 1 t|) _
  rcases lt_trichotomy x 0 with h|h|h
  · have hh : second (↑(-x):ℂ) = second (x:ℂ) := by ext t;rw [Complex.ofReal_neg,second_neg]
    simpa only [hh,abs_neg] using aux (-x) (by linarith)
  · subst x
    simp [show second 0 = (fun _ => (0:ℝ)) from funext second_zero]
  · exact aux _ h

end EC2.Hanner
