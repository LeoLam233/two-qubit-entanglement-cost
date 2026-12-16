import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-!
Logarithmic atoms on a real line. All integrals are ordinary Lebesgue
integrals of the displayed cancellations, not separate principal values.
-/
noncomputable section
open MeasureTheory Filter Set Topology
namespace EC2.Hanner

def logAt (z : ℂ) (t : ℝ) := Real.log ‖(t:ℂ) - z‖
def second (z : ℂ) (t : ℝ) := logAt z t + logAt z (-t) - 2 * Real.log t
def first (z : ℂ) (t : ℝ) := (logAt z t - logAt z (-t)) / t

lemma logAt_real (x t : ℝ) : logAt (x:ℂ) t = Real.log (t-x) := by
  rw [logAt, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.log_abs]

lemma logAt_neg (z : ℂ) (t : ℝ) : logAt z (-t) = Real.log ‖(t:ℂ)+z‖ := by
  rw [logAt, Complex.ofReal_neg, neg_sub_left, norm_neg, add_comm]

lemma logAt_neg_arg (z : ℂ) (t : ℝ) : logAt (-z) t = logAt z (-t) := by
  rw [logAt_neg,logAt,sub_neg_eq_add]

lemma first_even (z : ℂ) (t : ℝ) : first z (-t) = first z t := by
  rw [first,first,neg_neg,← neg_sub,neg_div_neg_eq]

lemma second_even (z : ℂ) (t : ℝ) : second z (-t) = second z t := by
  rw [second,second,neg_neg,Real.log_neg_eq_log,add_comm]

lemma second_neg (z : ℂ) (t : ℝ) : second (-z) t = second z t := by
  rw [second,second,logAt_neg_arg,logAt_neg_arg,neg_neg,add_comm]

lemma first_neg (z : ℂ) (t : ℝ) : first (-z) t = -first z t := by
  rw [first,first,logAt_neg_arg,logAt_neg_arg,neg_neg,← neg_sub,neg_div]

@[simp] lemma first_zero (t : ℝ) : first 0 t = 0 := by
  simp [first,logAt]
@[simp] lemma second_zero (t : ℝ) : second 0 t = 0 := by
  simp [second,logAt,Real.log_abs,two_mul]

@[fun_prop] lemma measurable_logAt (z : ℂ) : Measurable (logAt z) := by
  unfold logAt; fun_prop
@[fun_prop] lemma measurable_second (z : ℂ) : Measurable (second z) := by
  unfold second logAt; fun_prop
@[fun_prop] lemma measurable_first (z : ℂ) : Measurable (first z) := by
  unfold first logAt; fun_prop

lemma logAt_interval (z : ℂ) (a b : ℝ) : IntervalIntegrable (logAt z) volume a b := by
  have h : AnalyticOnNhd ℝ (fun t : ℝ => (t:ℂ)-z) (uIcc a b) := by
    intro x _
    exact (Complex.ofRealCLM.analyticAt x).sub analyticAt_const
  exact h.meromorphicOn.intervalIntegrable_log_norm

lemma small_log {w : ℂ} (h : ‖w‖ ≤ 1/2) : |Real.log ‖1-w‖| ≤ 2 * ‖w‖ := by
  have hl : 1 - ‖w‖ ≤ ‖1-w‖ := by simpa using norm_sub_norm_le (1:ℂ) w
  have hu : ‖1-w‖ ≤ 1 + ‖w‖ := by simpa using norm_sub_le (1:ℂ) w
  have hp : 0 < ‖1-w‖ := by linarith
  have ht := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at ht
  have hs : ‖1-w‖⁻¹ ≤ 1 + 2 * ‖w‖ := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith [norm_nonneg w]
  exact abs_le.mpr ⟨by linarith,by linarith [Real.log_le_sub_one_of_pos hp]⟩

set_option maxHeartbeats 500000 in
lemma even_tail {f : ℝ → ℝ} (hf : Measurable f) (he : ∀ t, f (-t) = f t)
    (hi : IntegrableOn f (Icc 0 2)) {C : ℝ}
    (ht : ∀ t : ℝ, 2 < t → |f t| ≤ C * (t^2)⁻¹) : Integrable f := by
  have htail : IntegrableOn f (Ioi 2) := by
    have ha := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1)
      (by norm_num : (0:ℝ)<2)).const_mul C
    apply ha.mono' hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht' : 2 < t)
    simpa [Real.norm_eq_abs, Real.rpow_neg (by linarith : 0 ≤ t), Real.rpow_two] using ht t ht'
  have hr : IntegrableOn f (Ici 0) := by
    have h : Icc (0:ℝ) 2 ∪ Ioi 2 = Ici 0 := by
      ext x
      simp
    rw [← h]
    exact hi.union htail
  have hr' : IntegrableOn f (Ici (-(0:ℝ))) := by simpa
  have hl := hr'.comp_neg_Iic
  simp only [he] at hl
  rw [← integrableOn_univ, ← Iic_union_Ici (a := (0:ℝ))]
  exact hl.union hr

lemma second_scale {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ∀ᵐ t : ℝ, second ((r:ℂ)*z) t = second z (t/r) := by
  filter_upwards [Measure.ae_ne volume (0:ℝ), Measure.ae_ne volume (r*z.re),
    Measure.ae_ne volume (-(r*z.re))] with t ht ht' ht''
  have hn : (t:ℂ) - r*z ≠ 0 := sub_ne_zero.mpr (fun h => ht' (by
    simpa using congrArg Complex.re h))
  have hp : (t:ℂ) + r*z ≠ 0 := fun h => ht'' (by
    have he := congrArg Complex.re h
    simp at he
    linarith)
  have hm : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [second,second,logAt_neg,logAt_neg,logAt,logAt, Complex.ofReal_div,
    show (t:ℂ)/r-z = ((t:ℂ)-r*z)/r by field_simp,
    show (t:ℂ)/r+z = ((t:ℂ)+r*z)/r by field_simp, norm_div,norm_div,
    Real.log_div (norm_ne_zero_iff.mpr hn) (norm_ne_zero_iff.mpr hm),
    Real.log_div (norm_ne_zero_iff.mpr hp) (norm_ne_zero_iff.mpr hm),
    Complex.norm_real, Real.norm_eq_abs,Real.log_abs,Real.log_div ht hr.ne']
  ring

lemma first_scale {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ∀ᵐ t : ℝ, first ((r:ℂ)*z) t = first z (t/r) / r := by
  filter_upwards [Measure.ae_ne volume (r*z.re),
    Measure.ae_ne volume (-(r*z.re))] with t ht' ht''
  have hn : (t:ℂ) - r*z ≠ 0 := sub_ne_zero.mpr (fun h => ht' (by
    simpa using congrArg Complex.re h))
  have hp : (t:ℂ) + r*z ≠ 0 := fun h => ht'' (by
    have he := congrArg Complex.re h
    simp at he
    linarith)
  have hm : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [first,first,logAt_neg,logAt_neg,logAt,logAt,Complex.ofReal_div,
    show (t:ℂ)/r-z = ((t:ℂ)-r*z)/r by field_simp,
    show (t:ℂ)/r+z = ((t:ℂ)+r*z)/r by field_simp,norm_div,norm_div,
    Real.log_div (norm_ne_zero_iff.mpr hn) (norm_ne_zero_iff.mpr hm),
    Real.log_div (norm_ne_zero_iff.mpr hp) (norm_ne_zero_iff.mpr hm)]
  rw [sub_sub_sub_cancel_right,div_div_eq_mul_div,div_right_comm,mul_div_cancel_right₀ _ hr.ne']

end EC2.Hanner
