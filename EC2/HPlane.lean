import EC2.HProjection
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.Module

/-!
The two-dimensional density, its covariance under swaps and shears, and
its projection onto the first axis. No choice of an eigenbasis varies
with the coordinates of the plane.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set Topology Matrix
open scoped Matrix Matrix.Norms.L2Operator
namespace EC2.Hanner

abbrev twoD := (volume : Measure ℝ).prod (volume : Measure ℝ)

variable {n : Type} [Fintype n] [DecidableEq n] {A B : Mat n}

def plane (A B : Mat n) (p : ℝ × ℝ) :=
  if p.1 = 0 then 0 else both (p.1 • B + (-p.2) • A) (p.1⁻¹ • A)

lemma cap_meas {X : Type} [MeasurableSpace X] {D F : X → Mat n}
    (hd : Measurable D) (hf : Measurable F) : Measurable (fun x => cap (D x) (F x)) := by
  have h : Measurable (Function.uncurry (fun x t => curve (D x) (F x) t)) := by
    simp only [Function.uncurry,curve]
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right.measurable

@[fun_prop] lemma plane_meas (A B : Mat n) : Measurable (plane A B) := by
  unfold plane both
  apply Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const
  exact (cap_meas (by fun_prop) (by fun_prop)).add (cap_meas (by fun_prop) (by fun_prop))

lemma direction (h : Regular A B) {x y : ℝ} (hx : x ≠ 0) :
    IsUnit (x • B + (-y) • A) ∧ (x • B + (-y) • A).IsHermitian :=
  ⟨h.swap.2.2 _ _ (Or.inl hx),(h.2.1.smul (IsSelfAdjoint.all x)).add (h.1.smul (IsSelfAdjoint.all (-y)))⟩

lemma plane_nonneg (h : Regular A B) (p : ℝ × ℝ) : 0 ≤ plane A B p := by
  unfold plane
  split_ifs with hx
  · exact le_rfl
  obtain ⟨hu,hd⟩ := direction h (y := p.2) hx
  exact both_nonneg hu hd _

lemma both_neg_left (D F : Mat n) : both (-D) F = both D F := by
  simpa using both_scale D F (-1)

lemma plane_swap (h : Regular A B) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    plane B A (y,x) = plane A B (x,y) := by
  obtain ⟨hu,hd⟩ := direction h (y := y) hx
  have he : y⁻¹ • B = x⁻¹ • A + (1/(x*y)) • (x • B + (-y) • A) := by
    rw [smul_add,smul_smul,smul_smul,show 1/(x*y)*x=y⁻¹ by field_simp,
      show 1/(x*y)*(-y) = -x⁻¹ by field_simp]
    module
  simp only [plane,if_neg hx,if_neg hy]
  rw [show y • A + (-x) • B = -(x • B + (-y) • A) by module, both_neg_left,he,
    both_shift hu hd]

lemma plane_shear (h : Regular A B) (t : ℝ) {x y : ℝ} (hx : x ≠ 0) (hy : x+t*y ≠ 0) :
    plane (A+t • B) B (x+t*y,y) = plane A B (x,y) := by
  obtain ⟨hu,hd⟩ := direction h (y := y) hx
  have he : (x+t*y)⁻¹ • (A+t • B) = x⁻¹ • A + (t/(x*(x+t*y))) • (x • B + (-y) • A) := by
    rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul,
      show t/(x*(x+t*y))*x=(x+t*y)⁻¹*t by field_simp,
      show t/(x*(x+t*y))*(-y) = (x+t*y)⁻¹-x⁻¹ by field_simp; ring]
    module
  simp only [plane,if_neg hx,if_neg hy]
  rw [show (x+t*y) • B + (-y) • (A+t • B) = x • B + (-y) • A by module,
    he,both_shift hu hd]

lemma plane_line (A B : Mat n) {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    plane A B (x,y) = |x⁻¹| * both ((y/(-x)) • A+B) (|x⁻¹| • A) := by
  have he : x • B + (-y) • A = x • ((y/(-x)) • A+B) := by
    rw [smul_add,smul_smul,show x*(y/(-x))= -y by field_simp, add_comm]
  simp only [plane,if_neg hx]
  rw [he,both_scale]
  rcases le_total 0 x⁻¹ with h | h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,neg_smul, both_even]

theorem plane_projection [Nonempty n] (h : Regular A B) {x : ℝ} (hx : x ≠ 0) :
    Integrable (fun y : ℝ => plane A B (x,y)) ∧
    (∫ y : ℝ, plane A B (x,y)) = profile h.1 |x⁻¹| := by
  obtain ⟨hi,he⟩ := slope_projection h (abs_nonneg x⁻¹)
  simp_rw [plane_line A B hx]
  refine ⟨(hi.comp_div (neg_ne_zero.mpr hx)).const_mul _,?_⟩
  rw [integral_const_mul,Measure.integral_comp_div
    (fun c : ℝ => both (c • A+B) (|x⁻¹| • A)),he,smul_eq_mul,abs_neg,abs_inv,
    ← mul_assoc,inv_mul_cancel₀ (abs_ne_zero.mpr hx),one_mul]

end EC2.Hanner
