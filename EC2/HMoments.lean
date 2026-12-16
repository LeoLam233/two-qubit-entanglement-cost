import EC2.HPlane

/-!
Integrability of the weighted density and its exact directional moments.
The universal normalization is left as one strictly positive real integral.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set Topology Matrix
open scoped Matrix
namespace EC2.Hanner

def radial (q x : ℝ) := 4*kappa * |x|^(q-1) * max (1-|x|) 0
def normalization (q : ℝ) := ∫ x, radial q x

variable {q : ℝ}

lemma radial_integrable (hq : 2 ≤ q) : Integrable (radial q) := by
  have hc : Continuous (radial q) := by
    have h₀ : 0 ≤ q-1 := by linarith
    unfold radial
    fun_prop
  have hi : IntegrableOn (radial q) (Icc (-1:ℝ) 1) := hc.integrableOn_Icc (a := -1) (b := 1)
  have he : (Icc (-1:ℝ) 1).indicator (radial q) = radial q := by
    ext x
    by_cases hx : x ∈ Icc (-1:ℝ) 1
    · rw [indicator_of_mem hx]
    rw [indicator_of_notMem hx,radial,max_eq_right (show 1-|x| ≤ 0 by
      have hm : ¬ |x| ≤ 1 := fun h => hx (abs_le.mp h)
      linarith),mul_zero]
  exact he ▸ (integrable_indicator_iff measurableSet_Icc).mpr hi

lemma normalization_pos (hq : 2 ≤ q) : 0 < normalization q := by
  have hk := kappa_pos
  apply (integral_pos_iff_support_of_nonneg (fun x => by
    simp only [Pi.zero_apply,radial]; positivity) (radial_integrable hq)).mpr
  refine lt_of_lt_of_le (show 0 < volume (Ioo (0:ℝ) 1) by simp) (measure_mono ?_)
  intro x hx
  rw [Function.mem_support,radial,abs_of_pos hx.1,max_eq_left (sub_nonneg.mpr hx.2.le)]
  have h₁ := hx.1
  have h₂ := sub_pos.mpr hx.2
  positivity

lemma radial_scale (hq : 2 ≤ q) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    |x|^q * (4 * kappa * max (|x⁻¹|-r⁻¹) 0) = r^(q-1) * radial q (x/r) := by
  by_cases hx : x = 0
  · simp [hx,radial,Real.zero_rpow (by linarith : q ≠ 0),
      Real.zero_rpow (by linarith : q-1 ≠ 0)]
  have hu := abs_pos.mpr hx
  have he : max (|x⁻¹|-r⁻¹) 0 = |x|⁻¹ * max (1-|x|/r) 0 := by
    rw [mul_max_of_nonneg _ _ (inv_pos.mpr hu).le, mul_zero,abs_inv]
    congr 1
    field_simp
  rw [he,radial,abs_div,abs_of_pos hr,Real.div_rpow hu.le hr.le,Real.rpow_sub_one hu.ne']
  have hn := (Real.rpow_pos_of_pos hr (q-1)).ne'
  field_simp

lemma radial_data (hq : 2 ≤ q) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : ℝ => |x|^q * (4 * kappa * max (|x⁻¹|-r⁻¹) 0)) ∧
    (∫ x : ℝ, |x|^q * (4 * kappa * max (|x⁻¹|-r⁻¹) 0)) =
      normalization q * r^q := by
  simp_rw [radial_scale hq hr]
  refine ⟨((radial_integrable hq).comp_div hr.ne').const_mul _,?_⟩
  rw [integral_const_mul,Measure.integral_comp_div,abs_of_pos hr,smul_eq_mul,
    Real.rpow_sub_one hr.ne',normalization]
  field_simp

variable {n : Type} [Fintype n] [DecidableEq n] {A B : Mat n}

def power (h : A.IsHermitian) (q : ℝ) := ∑ i, |h.eigenvalues i|^q

lemma power_pos [Nonempty n] (h : A.IsHermitian) (hu : IsUnit A) (q : ℝ) :
    0 < power h q :=
  Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (abs_pos.mpr (eig_ne_zero h hu i)) _)
    Finset.univ_nonempty

lemma profile_power (h : A.IsHermitian) (hu : IsUnit A) (hq : 2 ≤ q) :
    Integrable (fun x : ℝ => |x|^q * profile h |x⁻¹|) ∧
    (∫ x : ℝ, |x|^q * profile h |x⁻¹|) = normalization q * power h q := by
  have hi (i : n) := radial_data hq (abs_pos.mpr (eig_ne_zero h hu i))
  simp only [profile,power,Finset.mul_sum,abs_inv]
  simp only [abs_inv] at hi
  refine ⟨integrable_finsetSum _ (fun i _ => (hi i).1),?_⟩
  rw [integral_finsetSum _ (fun i _ => (hi i).1)]
  exact Finset.sum_congr rfl (fun i _ => (hi i).2)

def weighted (A B : Mat n) (q : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  |f p|^q * plane A B p

def Moment (A B : Mat n) (q : ℝ) (f : ℝ × ℝ → ℝ) (m : ℝ) :=
  Integrable (weighted A B q f) twoD ∧
  (∫ p, weighted A B q f p ∂twoD) = normalization q * m

lemma moment_fst [Nonempty n] (h : Regular A B) (hq : 2 ≤ q) :
    Moment A B q Prod.fst (power h.1 q) := by
  obtain ⟨hi,he⟩ := profile_power h.1 h.left hq
  have hm : Measurable (weighted A B q Prod.fst) := by unfold weighted; fun_prop
  have hp : (fun x => ∫ y : ℝ, weighted A B q Prod.fst (x,y)) =ᵐ[volume]
      (fun x : ℝ => |x|^q * profile h.1 |x⁻¹|) := by
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
    simp only [weighted,integral_const_mul,(plane_projection h hx).2]
  have hf : Integrable (weighted A B q Prod.fst) twoD := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    constructor
    · filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
      exact (plane_projection h hx).1.const_mul (|x|^q)
    have hn (x y : ℝ) : ‖weighted A B q Prod.fst (x,y)‖ =
        weighted A B q Prod.fst (x,y) := by
      rw [weighted,Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (plane_nonneg h _))]
    simp_rw [hn]
    exact hi.congr hp.symm
  exact ⟨hf,(integral_prod _ hf).trans ((integral_congr_ae hp).trans he)⟩

end EC2.Hanner
