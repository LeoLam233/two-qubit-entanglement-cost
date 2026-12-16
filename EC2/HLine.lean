import EC2.HFactors
import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
Line integrals of the log determinant. A line parallel to D has a
nonnegative mass because the reference line passes through zero in the
space of Hermitian matrices. Translating a point along the same line
does not change this mass: it shifts every polynomial zero by a real.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set Topology Matrix
open scoped Matrix Matrix.Norms.L2Operator
namespace EC2.Hanner

variable {n : Type} [Fintype n] [DecidableEq n]

def curve (D F : Mat n) (t : ℝ) :=
  potential (F + t • D) + potential (F + (-t) • D) - potential (t • D) - potential ((-t) • D)
def cap (D F : Mat n) := ∫ t, curve D F t
def both (D F : Mat n) := cap D F + cap D (-F)
def edge (D F : Mat n) (t : ℝ) :=
  (potential (F + t • D) - potential (F + (-t) • D)) / t
def jump (D F : Mat n) := ∫ t, edge D F t

@[fun_prop] lemma potential_measurable : Measurable (potential (n := n)) := by
  unfold potential
  exact (show Continuous (fun X : Mat n => ‖(1-X).det‖) by fun_prop).measurable.log

variable {D F : Mat n} {r s : n → ℂ}

lemma edge_expansion (h : Factors D F r) (hD : IsUnit D) :
    ∀ᵐ t : ℝ, edge D F t = ∑ i, first (r i) t := by
  filter_upwards [ae_no_roots r] with t ht
  rw [edge,h.log hD ht.1,h.log hD ht.2,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,
    Finset.sum_div]
  rfl

lemma curve_expansion (h : Factors D F r) (h0 : Factors D 0 s) (hD : IsUnit D) :
    ∀ᵐ t : ℝ, curve D F t = (∑ i, second (r i) t) - ∑ i, second (s i) t := by
  filter_upwards [ae_no_roots r, ae_no_roots s] with t ht ht'
  have h₁ := h0.log hD ht'.1
  have h₂ := h0.log hD ht'.2
  rw [zero_add] at h₁ h₂
  rw [curve,h.log hD ht.1,h.log hD ht.2,h₁,h₂]
  simp only [second,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  ring

lemma first_sum_integrable (r : n → ℂ) : Integrable (fun t => ∑ i, first (r i) t) :=
  integrable_finsetSum _ fun i _ => (arc_data _).1
lemma second_sum_integrable (r : n → ℂ) : Integrable (fun t => ∑ i, second (r i) t) :=
  integrable_finsetSum _ fun i _ => (second_data _).1

lemma jump_formula (h : Factors D F r) (hD : IsUnit D) :
    jump D F = ∑ i, arc (r i) := by
  rw [jump,integral_congr_ae (edge_expansion h hD),
    integral_finsetSum _ (fun i _ => (arc_data (r i)).1)]
  rfl

lemma edge_data (hD : IsUnit D) (F : Mat n) :
    Integrable (edge D F) ∧ (∫ t, ‖edge D F t‖) ≤ Fintype.card n * arcBound := by
  obtain ⟨r,hr⟩ := factors_exist hD F
  have he := edge_expansion hr hD
  have hi := (first_sum_integrable r).congr (he.mono fun t ht => ht.symm)
  refine ⟨hi,?_⟩
  have hif (i : n) (_ : i ∈ (Finset.univ : Finset n)) :
      Integrable (fun t => |first (r i) t|) := (arc_data _).1.abs
  calc
    _ ≤ ∫ t, ∑ i, |first (r i) t| := by
      apply integral_mono_ae hi.norm (integrable_finsetSum _ hif)
      filter_upwards [he] with t ht
      rw [ht]
      simpa [Real.norm_eq_abs] using norm_sum_le (Finset.univ : Finset n)
        (fun i => first (r i) t)
    _ = ∑ i, ∫ t, |first (r i) t| := integral_finsetSum _ hif
    _ ≤ ∑ _ : n, arcBound := Finset.sum_le_sum fun _ _ => (arc_data _).2.1
    _ = _ := by simp

lemma jump_bound (hD : IsUnit D) (F : Mat n) :
    ‖jump D F‖ ≤ Fintype.card n * arcBound :=
  (norm_integral_le_integral_norm _).trans (edge_data hD F).2

lemma jump_scale (D F : Mat n) {k : ℝ} (hk : 0 < k) :
    jump (k • D) F = jump D F := by
  have he (t : ℝ) : edge (k • D) F t = k * edge D F (k*t) := by
    rw [edge,edge,smul_smul,smul_smul,mul_comm t k, neg_mul]
    by_cases ht : t = 0
    · simp [ht]
    field_simp
  unfold jump
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hk),
    smul_eq_mul,mul_inv_cancel_left₀ hk.ne']

lemma jump_neg (D F : Mat n) : jump (-D) F = -jump D F := by
  rw [jump,jump,← integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    simp only [edge, smul_neg, neg_smul, neg_neg]
    ring

lemma cap_formula (h : Factors D F r) (hD : IsUnit D) (hd : D.IsHermitian) :
    cap D F = ∑ i, 2 * |(r i).im| * liftMass := by
  let s (i : n) := ((hd.eigenvalues i:ℂ))⁻¹
  have hs : Factors D 0 s := real_spectral_factors hd hD
  rw [cap,integral_congr_ae (curve_expansion h hs hD),
    integral_sub (second_sum_integrable _) (second_sum_integrable _),
    integral_finsetSum _ (fun i _ => (second_data (r i)).1),
    integral_finsetSum _ (fun i _ => (second_data (s i)).1)]
  simp only [fun z => (second_data z).2.1]
  simp [s]

lemma cap_nonneg (hD : IsUnit D) (hd : D.IsHermitian) (F : Mat n) : 0 ≤ cap D F := by
  obtain ⟨r,hr⟩ := factors_exist hD F
  rw [cap_formula hr hD hd]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) liftMass_nonneg

lemma cap_shift (hD : IsUnit D) (hd : D.IsHermitian) (F : Mat n) (t : ℝ) :
    cap D (F + t • D) = cap D F := by
  obtain ⟨r,hr⟩ := factors_exist hD F
  rw [cap_formula (hr.shift _) hD hd,cap_formula hr hD hd]
  simp

lemma cap_scale (D F : Mat n) (t : ℝ) :
    cap (t • D) F = |t⁻¹| * cap D F := by
  have he (u : ℝ) : curve (t • D) F u = curve D F (t*u) := by
    simp only [curve,smul_smul,neg_mul,mul_comm u t]
  unfold cap
  simp_rw [he]
  exact Measure.integral_comp_mul_left _ _

lemma both_nonneg (hD : IsUnit D) (hd : D.IsHermitian) (F : Mat n) : 0 ≤ both D F :=
  add_nonneg (cap_nonneg hD hd _) (cap_nonneg hD hd _)

lemma both_shift (hD : IsUnit D) (hd : D.IsHermitian) (F : Mat n) (t : ℝ) :
    both D (F + t • D) = both D F := by
  rw [both,both,cap_shift hD hd,neg_add,← neg_smul,cap_shift hD hd]

lemma both_scale (D F : Mat n) (t : ℝ) : both (t • D) F = |t⁻¹| * both D F := by
  rw [both,both,cap_scale,cap_scale,mul_add]

lemma both_even (D F : Mat n) : both D (-F) = both D F := by
  rw [both,both,neg_neg,add_comm]

lemma second_sum_norm [Nonempty n] (h : Factors D F r) (hD : IsUnit D) :
    (∫ t, ‖∑ i, second (r i) t‖) ≤ Fintype.card n * (‖D⁻¹*(1-F)‖ * baseMass) := by
  have hif (i : n) (_ : i ∈ (Finset.univ : Finset n)) :
      Integrable (fun t => |second (r i) t|) := (second_data _).1.abs
  calc
    _ ≤ ∫ t, ∑ i, |second (r i) t| := by
      apply integral_mono (second_sum_integrable _).norm (integrable_finsetSum _ hif)
      intro t
      simpa [Real.norm_eq_abs] using norm_sum_le (Finset.univ : Finset n)
        (fun i => second (r i) t)
    _ = ∑ i, ∫ t, |second (r i) t| := integral_finsetSum _ hif
    _ ≤ ∑ _ : n, ‖D⁻¹*(1-F)‖ * baseMass := Finset.sum_le_sum fun i _ =>
      (second_data (r i)).2.2.trans (mul_le_mul_of_nonneg_right (h.bound hD i) baseMass_nonneg)
    _ = _ := by simp

lemma curve_data [Nonempty n] (hD : IsUnit D) (F : Mat n) :
    Integrable (curve D F) ∧ (∫ t, ‖curve D F t‖) ≤
      Fintype.card n * (‖D⁻¹*(1-F)‖ * baseMass) +
      Fintype.card n * (‖D⁻¹*(1-(0:Mat n))‖ * baseMass) := by
  obtain ⟨r,hr⟩ := factors_exist hD F
  obtain ⟨s,hs⟩ := factors_exist hD 0
  have he := curve_expansion hr hs hD
  have hi := ((second_sum_integrable r).sub (second_sum_integrable s)).congr (he.mono fun t ht => ht.symm)
  refine ⟨hi,?_⟩
  have hi₁ := (second_sum_integrable r).norm
  have hi₂ := (second_sum_integrable s).norm
  refine le_trans ?_ (add_le_add (second_sum_norm hr hD) (second_sum_norm hs hD))
  rw [← integral_add hi₁ hi₂]
  apply integral_mono_ae hi.norm (hi₁.add hi₂)
  filter_upwards [he] with t ht
  rw [ht]
  exact norm_sub_le _ _

end EC2.Hanner
