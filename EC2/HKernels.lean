import EC2.HSecond

/-! The total masses and the L¹ estimates used to justify the two Fubini exchanges. -/
noncomputable section
open MeasureTheory Filter Set Topology
namespace EC2.Hanner

def arc (z : ℂ) := ∫ t : ℝ, first z t
def arcBound := ∫ t : ℝ, |first 1 t|
def unitDir (z : ℂ) := z / (‖z‖:ℂ)
lemma unitDir_norm {z : ℂ} (hz : z ≠ 0) : ‖unitDir z‖ = 1 := by
  simp [unitDir,norm_div,norm_ne_zero_iff.mpr hz]

lemma arc_data (z : ℂ) : Integrable (first z) ∧ (∫ t : ℝ, |first z t|) ≤ arcBound ∧
    arc z = arc (unitDir z) := by
  by_cases hz : z = 0
  · subst z
    have hn : 0 ≤ arcBound := integral_nonneg fun _ => abs_nonneg _
    simpa [unitDir,show first 0 = fun _ => (0:ℝ) from funext first_zero] using hn
  have hr := norm_pos_iff.mpr hz
  have h := first_scale hr (unitDir z)
  rw [show (‖z‖:ℂ) * unitDir z = z from mul_div_cancel₀ _ (by exact_mod_cast hr.ne')] at h
  change first z =ᵐ[volume] (fun t => first (unitDir z) (t/‖z‖)/‖z‖) at h
  have hi := first_unit_integrable (unitDir_norm hz)
  refine ⟨((hi.comp_div hr.ne').div_const _).congr h.symm,?_,?_⟩
  · rw [integral_congr_ae (h.mono fun t ht => congrArg abs ht)]
    simp only [abs_div, abs_of_pos hr]
    rw [integral_div, Measure.integral_comp_div (fun t => |first (unitDir z) t|),
      abs_of_pos hr,smul_eq_mul,mul_div_cancel_left₀ _ hr.ne']
    apply integral_mono_ae hi.abs first_one_integrable.abs
    filter_upwards [Measure.ae_ne volume (0:ℝ),Measure.ae_ne volume (1:ℝ),
      Measure.ae_ne volume (-1:ℝ)] with t ht ht' ht''
    exact first_bound ht ht' ht'' (unitDir_norm hz)
  · rw [arc,arc,integral_congr_ae h, integral_div,Measure.integral_comp_div,abs_of_pos hr,
      smul_eq_mul,mul_div_cancel_left₀ _ hr.ne']

lemma arc_real {x : ℝ} (hx : x ≠ 0) :
    arc (x:ℂ) = if 0 < x then -kappa else kappa := by
  rw [(arc_data _).2.2]
  rcases lt_or_gt_of_ne hx with h|h
  · have he : unitDir (x:ℂ) = -1 := by
      rw [unitDir, Complex.norm_real,Real.norm_eq_abs,abs_of_neg h,Complex.ofReal_neg]
      have hn : (x:ℂ) ≠ 0 := by exact_mod_cast hx
      field_simp
    rw [he,if_neg h.not_gt,arc,kappa,← integral_neg]
    simp_rw [first_neg]
  have he : unitDir (x:ℂ) = 1 := by
    rw [unitDir, Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,div_self]
    exact_mod_cast hx
  rw [he,if_pos h,kappa,neg_neg,arc]

lemma arc_continuous_seq {z : ℂ} (hz : z ≠ 0) {a : ℕ → ℂ}
    (ha : Tendsto a atTop (𝓝 z)) : Tendsto (fun n => arc (a n)) atTop (𝓝 (arc z)) := by
  have ht : Tendsto (fun n => unitDir (a n)) atTop (𝓝 (unitDir z)) :=
    ha.div (Complex.continuous_ofReal.continuousAt.tendsto.comp ha.norm)
      (by exact_mod_cast (norm_ne_zero_iff.mpr hz))
  rw [(arc_data z).2.2]
  simp_rw [fun n => (arc_data (a n)).2.2]
  unfold arc
  refine tendsto_integral_of_dominated_convergence (fun t => |first 1 t|)
    (fun _ => (measurable_first _).aestronglyMeasurable) first_one_integrable.abs ?_ ?_
  · intro n
    filter_upwards [Measure.ae_ne volume (0:ℝ),Measure.ae_ne volume (1:ℝ),
      Measure.ae_ne volume (-1:ℝ)] with t ht ht' ht''
    rw [Real.norm_eq_abs]
    by_cases hn : a n = 0
    · simp [hn,unitDir]
    exact first_bound ht ht' ht'' (unitDir_norm hn)
  · filter_upwards [Measure.ae_ne volume (unitDir z).re,
      Measure.ae_ne volume (-(unitDir z).re)] with t ht₀ ht₁
    have hne : (t:ℂ) - unitDir z ≠ 0 := sub_ne_zero.mpr fun h => ht₀ (by
      simpa using congrArg Complex.re h)
    have hne' : ((-t:ℝ):ℂ) - unitDir z ≠ 0 := sub_ne_zero.mpr fun h => ht₁ (by
      have he := congrArg Complex.re h
      simp at he
      linarith)
    exact ((((tendsto_const_nhds.sub ht).norm.log (norm_ne_zero_iff.mpr hne)).sub
      ((tendsto_const_nhds.sub ht).norm.log (norm_ne_zero_iff.mpr hne'))).div_const t)

def rise (y t : ℝ) := logAt ((y:ℂ)*Complex.I) t - Real.log t
def liftMass := ∫ t, rise 1 t
def baseMass := (∫ t : ℝ, |second 1 t|) + 2 * liftMass

lemma log_imag_neg (y t : ℝ) :
    logAt ((-y:ℝ)*Complex.I) t = logAt ((y:ℂ)*Complex.I) t := by
  unfold logAt
  congr 1
  rw [Complex.norm_def, Complex.norm_def]
  congr 1
  simp [Complex.normSq_apply]

lemma rise_integral (y : ℝ) : Integrable (rise y) ∧
    (∫ t, rise y t) = |y| * liftMass ∧ (∀ᵐ t : ℝ, 0 ≤ rise y t) := by
  have hn (a : ℝ) : ∀ᵐ t : ℝ, 0 ≤ rise a t := by
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with t ht
    rw [rise,logAt,sub_nonneg,← Real.log_abs t]
    apply Real.log_le_log (abs_pos.mpr ht)
    simpa using Complex.abs_re_le_norm ((t:ℂ)-(a:ℂ)*Complex.I)
  have he (t : ℝ) : rise 1 t = second Complex.I t / 2 := by
    have hs := log_imag_neg 1 t
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul,logAt_neg_arg] at hs
    rw [rise,second,hs,Complex.ofReal_one,one_mul]
    ring
  have hi : Integrable (rise 1) := by
    rw [funext he]
    exact (second_unit_integrable Complex.norm_I).div_const _
  refine ⟨?_,?_,hn y⟩
  all_goals
    by_cases h : y = 0
    · have h0 : rise 0 = (fun _ => (0:ℝ)) := by ext t; simp [rise,logAt]
      simp [h,h0]
    have hr := abs_pos.mpr h
    have hs : ∀ᵐ t : ℝ, rise y t = rise 1 (t/|y|) := by
      have hy : rise y = rise |y| := by
        rcases le_total 0 y with hp|hm
        · rw [abs_of_nonneg hp]
        rw [abs_of_nonpos hm]
        funext t
        rw [rise,rise,log_imag_neg]
      filter_upwards [second_scale hr Complex.I] with t ht
      rw [hy,he,← ht,second,rise,← logAt_neg_arg,← neg_mul,← Complex.ofReal_neg,log_imag_neg]
      ring
    change rise y =ᵐ[volume] (fun t => rise 1 (t/|y|)) at hs
    first | exact (hi.comp_div hr.ne').congr hs.symm
          | rw [integral_congr_ae hs, Measure.integral_comp_div,abs_abs,smul_eq_mul,liftMass]

lemma second_split (z : ℂ) :
    ∀ᵐ t : ℝ, second z t = second (z.re:ℂ) t + rise z.im (t-z.re) + rise z.im (-t-z.re) := by
  have he (t : ℝ) : logAt z t = logAt (z.re:ℂ) t + rise z.im (t-z.re) := by
    rw [rise, logAt_real, add_sub_cancel, logAt,logAt]
    congr 2
    rw [Complex.ofReal_sub,sub_sub,Complex.re_add_im]
  exact Eventually.of_forall fun t => by rw [second,second,he t,he (-t)]; ring

end EC2.Hanner

namespace EC2.Hanner

lemma liftMass_nonneg : 0 ≤ liftMass := integral_nonneg_of_ae (rise_integral 1).2.2
lemma baseMass_nonneg : 0 ≤ baseMass := add_nonneg (integral_nonneg fun _ => abs_nonneg _)
  (mul_nonneg (by norm_num) liftMass_nonneg)
lemma arcBound_nonneg : 0 ≤ arcBound := integral_nonneg fun _ => abs_nonneg _

theorem second_data (z : ℂ) : Integrable (second z) ∧
    (∫ t : ℝ, second z t) = 2 * |z.im| * liftMass ∧
    (∫ t : ℝ, |second z t|) ≤ ‖z‖ * baseMass := by
  let f (t : ℝ) := rise z.im (t-z.re)
  obtain ⟨hr,hr',hr''⟩ := second_real z.re
  obtain ⟨hi,hi',hn⟩ := rise_integral z.im
  have hf : Integrable f := hi.comp_sub_right z.re
  have he : ∫ t, f t = |z.im| * liftMass := by
    simp only [f,sub_eq_add_neg,integral_add_right_eq_self,hi']
  have hab : ∫ t, |f t| = |z.im| * liftMass := by
    simp only [f,sub_eq_add_neg]
    rw [integral_add_right_eq_self (fun t => |rise z.im t|)]
    exact (integral_congr_ae (hn.mono fun t ht => abs_of_nonneg ht)).trans hi'
  have hsplit : second z =ᵐ[volume] second (z.re:ℂ) + f + (fun t => f (-t)) := second_split z
  have hs : Integrable (second z) := ((hr.add hf).add hf.comp_neg).congr hsplit.symm
  refine ⟨hs,?_,?_⟩
  · rw [integral_congr_ae (second_split z)]
    change (∫ t, second (z.re:ℂ) t + f t + f (-t)) = _
    rw [integral_add (f := fun t => second (z.re:ℂ) t + f t) (hr.add hf) hf.comp_neg,integral_add hr hf,integral_neg_eq_self,he,hr']
    ring
  · have hle : (∫ t, |second z t|) ≤
        ∫ t, |second (z.re:ℂ) t| + |f t| + |f (-t)| := by
      apply integral_mono_ae hs.abs ((hr.abs.add hf.abs).add hf.abs.comp_neg)
      filter_upwards [second_split z] with t ht
      rw [ht]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    refine hle.trans ?_
    rw [integral_add (f := fun t => |second (z.re:ℂ) t| + |f t|) (hr.abs.add hf.abs) hf.abs.comp_neg,integral_add hr.abs hf.abs,
      integral_neg_eq_self (fun t => |f t|),hab,hr'',baseMass]
    have h1 := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z)
      (show 0 ≤ ∫ t, |second 1 t| from integral_nonneg fun _ => abs_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) liftMass_nonneg
    linarith

end EC2.Hanner
