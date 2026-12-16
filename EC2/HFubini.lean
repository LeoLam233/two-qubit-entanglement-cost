import EC2.HStrip

/-!
The two Fubini exchanges are justified by different bounds. On the bounded
slope range the second-difference bound uses the continuous matrix inverse.
For the end intervals there is no inverse bound: the endpoint kernels
already have a uniform scale-invariant bound.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set Topology Matrix
open scoped Matrix Matrix.Norms.L2Operator
namespace EC2.Hanner

lemma product_integrable {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Continuous g)
    (hi : ∀ u, Integrable (f u)) (hb : ∀ u, (∫ t, ‖f u t‖) ≤ g u)
    (a b : ℝ) :
    Integrable (Function.uncurry f) ((volume.restrict (uIoc a b)).prod volume) := by
  rw [integrable_prod_iff hf.aestronglyMeasurable]
  refine ⟨Eventually.of_forall hi,?_⟩
  have hm : Integrable g (volume.restrict (uIoc a b)) :=
    intervalIntegrable_iff.mp (hg.intervalIntegrable a b)
  apply hm.mono' hf.aestronglyMeasurable.norm.integral_prod_right'
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact hb u

variable {n : Type} [Fintype n] [DecidableEq n] {A B D : Mat n}

lemma edge_product (h : IsUnit D) (A : Mat n) (s : ℝ) :
    Integrable (Function.uncurry (fun u : ℝ => edge D (u • A)))
      ((volume.restrict (uIoc 0 s)).prod volume) := by
  refine product_integrable (f := fun u : ℝ => edge D (u • A)) ?_ (continuous_const (y := Fintype.card n * arcBound))
    (fun _ => (edge_data h _).1) (fun _ => (edge_data h _).2) 0 s
  unfold Function.uncurry edge
  fun_prop

lemma curve_product [Nonempty n] (h : Regular A B) (F : Mat n) (C : ℝ) :
    Integrable (Function.uncurry (fun c : ℝ => curve (c • A+B) F))
      ((volume.restrict (uIoc (-C) C)).prod volume) := by
  have hm : Continuous (fun c : ℝ => (c • A+B)⁻¹) := by
    rw [continuous_iff_continuousAt]
    intro c
    exact (inverse_cont (h.line c)).comp (f := fun c : ℝ => c • A+B) (by fun_prop)
  refine product_integrable (f := fun c : ℝ => curve (c • A+B) F) ?_ (g := fun c : ℝ =>
    Fintype.card n * (‖(c • A+B)⁻¹*(1-F)‖ * baseMass) +
      Fintype.card n * (‖(c • A+B)⁻¹*(1-(0:Mat n))‖ * baseMass))
    (by fun_prop) (fun c => (curve_data (h.line c) F).1) (fun c => (curve_data (h.line c) F).2) (-C) C
  unfold Function.uncurry curve
  fun_prop

def endpoint (A B : Mat n) (C u : ℝ) :=
  jump (C • A+B) (u • A) - jump ((-C) • A+B) (u • A)

lemma endpoint_interval (h : Regular A B) (C s : ℝ) :
    IntervalIntegrable (endpoint A B C) volume 0 s := by
  rw [intervalIntegrable_iff]
  exact (edge_product (h.line C) A s).integral_prod_left.sub
    (edge_product (h.line (-C)) A s).integral_prod_left

lemma cap_interval [Nonempty n] (h : Regular A B) (F : Mat n) (C : ℝ) :
    IntervalIntegrable (fun c : ℝ => cap (c • A+B) F) volume (-C) C :=
  intervalIntegrable_iff.mpr (curve_product h F C).integral_prod_left

lemma cap_strip [Nonempty n] (h : Regular A B) (C s : ℝ) :
    (∫ c in -C..C, cap (c • A+B) (s • A)) = ∫ u in 0..s, endpoint A B C u := by
  let f := fun u t : ℝ => edge (C • A+B) (u • A) t - edge ((-C) • A+B) (u • A) t
  have hi : Integrable (Function.uncurry f) ((volume.restrict (uIoc 0 s)).prod volume) :=
    (edge_product (h.line C) A s).sub (edge_product (h.line (-C)) A s)
  have he (u : ℝ) : endpoint A B C u = ∫ t, f u t :=
    (integral_sub (edge_data (h.line C) _).1 (edge_data (h.line (-C)) _).1).symm
  unfold cap
  simp_rw [he]
  rw [intervalIntegral_integral_swap (curve_product h (s • A) C),
    intervalIntegral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne volume (0:ℝ)] with v hv
  exact curve_strip h.left B C s hv

def endPair (A B : Mat n) (C u : ℝ) := endpoint A B C u - endpoint A B C (-u)
lemma endPair_interval (h : Regular A B) (C s : ℝ) :
    IntervalIntegrable (endPair A B C) volume 0 s := by
  apply (endpoint_interval h C s).sub
  simpa using (endpoint_interval h C (-s)).comp_mul_left (c := -1)

lemma both_strip [Nonempty n] (h : Regular A B) (C s : ℝ) :
    (∫ c in -C..C, both (c • A+B) (s • A)) = ∫ u in 0..s, endPair A B C u := by
  have hi : IntervalIntegrable (fun u => endpoint A B C (-u)) volume 0 s := by
    simpa using (endpoint_interval h C (-s)).comp_mul_left (c := -1)
  unfold both endPair
  rw [intervalIntegral.integral_add (cap_interval h _ C) (cap_interval h _ C),
    ← neg_smul,cap_strip h C s,cap_strip h C (-s),
    intervalIntegral.integral_sub (endpoint_interval h C s) hi,
    intervalIntegral.integral_comp_neg,neg_zero,intervalIntegral.integral_symm (-s) 0]
  ring

lemma endPair_bound (h : Regular A B) (C u : ℝ) :
    ‖endPair A B C u‖ ≤ 4 * (Fintype.card n * arcBound) := by
  have he (u : ℝ) : ‖endpoint A B C u‖ ≤
      Fintype.card n * arcBound + Fintype.card n * arcBound :=
    (norm_sub_le _ _).trans (add_le_add (jump_bound (h.line C) _) (jump_bound (h.line (-C)) _))
  exact ((norm_sub_le _ _).trans (add_le_add (he u) (he (-u)))).trans_eq (by ring)

end EC2.Hanner
