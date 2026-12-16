import EC2.EntropyScalar
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
The entropy of entanglement of a two-qubit ket depends convexly on
its concurrence.  Here the derivative computation only takes place
on (0,1); convexity on the closed interval follows by continuity.
-/
noncomputable section
open Set Real
namespace EC2.Entropy

def gap (c : ℝ) := Real.sqrt (1 - c ^ 2)
def logGap (t : ℝ) := Real.log ((1+t)/2) - Real.log ((1-t)/2)
def w' (c : ℝ) := c * logGap (gap c) / (2 * gap c)
def w'' (c : ℝ) := (logGap (gap c) - 2 * gap c) / (2 * gap c ^ 3)

lemma gap_props {c : ℝ} (hc : c ∈ Ioo 0 1) :
    gap c ∈ Ioo 0 1 ∧ gap c ^ 2 + c ^ 2 = 1 := by
  have h : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  have hsq : gap c ^ 2 = 1 - c ^ 2 := Real.sq_sqrt h.le
  exact ⟨⟨Real.sqrt_pos.mpr h, by nlinarith [hc.1]⟩, by linarith⟩

lemma gap_deriv {c : ℝ} (hc : c ∈ Ioo 0 1) :
    HasDerivAt gap (-c / gap c) c := by
  have h : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  have hd := (((hasDerivAt_id' c).fun_pow 2).const_sub 1).sqrt h.ne'
  convert hd using 1 <;> try rfl
  unfold gap
  norm_num
  ring

lemma logGap_deriv {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt logGap (2 / (1 - t^2)) t := by
  have hp : 0 < (1+t)/2 := by linarith [ht.1]
  have hm : 0 < (1-t)/2 := by linarith [ht.2]
  have h1 := (((hasDerivAt_id' t).const_add 1).div_const 2).log hp.ne'
  have h2 := (((hasDerivAt_id' t).const_sub 1).div_const 2).log hm.ne'
  convert h1.fun_sub h2 using 1 <;> try rfl
  rw [show 1 - t^2 = (1-t)*(1+t) by ring]
  have hn : 1 - t ≠ 0 := by linarith
  have hn' : 1 + t ≠ 0 := by linarith
  field_simp
  ring

lemma logGap_lower {t : ℝ} (ht : t ∈ Ioo 0 1) :
    2 * t ≤ logGap t := by
  have h := Real.sum_range_le_log_div ht.1.le ht.2 1
  have hp : 1+t ≠ 0 := by linarith [ht.1]
  have hm : 1-t ≠ 0 := by linarith [ht.2]
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_add, pow_one, div_one,
    Real.log_div hp hm] at h
  rw [logGap, Real.log_div hp (by norm_num), Real.log_div hm (by norm_num)]
  linarith

lemma hasDerivAt_wNats {c : ℝ} (hc : c ∈ Ioo 0 1) :
    HasDerivAt wNats (w' c) c := by
  obtain ⟨⟨h0,h1⟩,_⟩ := gap_props hc
  have h₂ : (1 + gap c) / 2 ≠ 0 := by linarith
  have h₃ : (1 + gap c) / 2 ≠ 1 := by linarith
  have hd := (Real.hasDerivAt_binEntropy h₂ h₃).comp c (((gap_deriv hc).const_add 1).div_const 2)
  convert hd using 1 <;> try rfl
  rw [w', logGap, show 1 - (1 + gap c) / 2 = (1 - gap c) / 2 by ring]
  ring

lemma hasDerivAt_w' {c : ℝ} (hc : c ∈ Ioo 0 1) :
    HasDerivAt w' (w'' c) c := by
  obtain ⟨ht,he⟩ := gap_props hc
  have h0 := ht.1
  have hc0 := hc.1
  have hdg := gap_deriv hc
  have hdl : HasDerivAt (fun x => logGap (gap x)) (-2 / (c * gap c)) c := by
    convert (logGap_deriv ht).comp c hdg using 1 <;> try rfl
    rw [show 1 - gap c ^ 2 = c ^ 2 by linarith]
    field_simp
  have hd := ((hasDerivAt_id' c).mul hdl).div (hdg.const_mul 2) (by positivity)
  convert hd using 1 <;> try rfl
  simp only [w'', Pi.mul_apply]
  field_simp
  linear_combination -(logGap (gap c)) * he

theorem wNats_convexOn : ConvexOn ℝ (Icc 0 1) wNats := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (f' := w') (f'' := w'') (convex_Icc 0 1)
  · unfold wNats
    fun_prop
  · intro c hc
    rw [interior_Icc] at hc
    exact (hasDerivAt_wNats hc).hasDerivWithinAt
  · intro c hc
    rw [interior_Icc] at hc
    exact (hasDerivAt_w' hc).hasDerivWithinAt
  · intro c hc
    rw [interior_Icc] at hc
    have ht := (gap_props hc).1
    exact div_nonneg (sub_nonneg.mpr (logGap_lower ht))
      (mul_nonneg (by norm_num) (pow_nonneg ht.1.le 3))

theorem wBits_convexOn : ConvexOn ℝ (Icc 0 1) wBits := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hsum
  have h := div_le_div_of_nonneg_right
    (wNats_convexOn.2 hx hy ha hb hsum) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  simpa only [wBits, smul_eq_mul, add_div, mul_div_assoc] using h

end EC2.Entropy
