import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
A global scalar supporting form of Hanner's inequality. This is the form
that will be integrated, so there is no measurable choice of tangent planes.
-/
noncomputable section
open Set Filter Topology

namespace EC2.Hanner

def oddPow (p x : ℝ) := if x < 0 then -(-x)^p else x^p

lemma oddPow_neg (p x : ℝ) (h : x ≤ 0) (hp : 0 < p) : oddPow p x = -(-x)^p := by
  rcases h.eq_or_lt with he|he
  · simp [he,oddPow, Real.zero_rpow hp.ne']
  · exact if_pos he

lemma oddPow_nonneg (p x : ℝ) (h : 0 ≤ x) : oddPow p x = x^p := if_neg h.not_gt

lemma oddPow_mul {y : ℝ} (hy : 0 < y) (p x : ℝ) :
    oddPow p (y*x) = y^p * oddPow p x := by
  by_cases h : x < 0
  · rw [oddPow, oddPow, if_pos (mul_neg_of_pos_of_neg hy h), if_pos h, ← mul_neg,
      Real.mul_rpow hy.le (neg_nonneg.mpr h.le), mul_neg]
  · have hx := le_of_not_gt h
    rw [oddPow_nonneg _ _ (mul_nonneg hy.le hx), oddPow_nonneg _ _ hx,
      Real.mul_rpow hy.le hx]

lemma oddPow_deriv {p : ℝ} (hp : 1 ≤ p) (x : ℝ) :
    HasDerivAt (oddPow p) (p * |x|^(p-1)) x := by
  have hp' : 0 < p := lt_of_lt_of_le one_pos hp
  have hl (hx : x ≤ 0) : HasDerivWithinAt (oddPow p) (p * |x|^(p-1)) (Iic 0) x := by
    have hd := (((hasDerivAt_id' x).neg).rpow_const (Or.inr hp)).neg
    rw [abs_of_nonpos hx]
    convert (hd.hasDerivWithinAt (s := Iic 0)).congr_of_mem (fun z hz => oddPow_neg p z hz hp') hx using 1
    all_goals simp only [Pi.neg_apply] <;> ring
  have hr (hx : 0 ≤ x) : HasDerivWithinAt (oddPow p) (p * |x|^(p-1)) (Ici 0) x := by
    rw [abs_of_nonneg hx]
    exact (Real.hasDerivAt_rpow_const (x := x) (Or.inr hp)).hasDerivWithinAt.congr_of_mem
      (fun z hz => oddPow_nonneg p z hz) hx
  rcases lt_trichotomy x 0 with h|h|h
  · exact (hl h.le).hasDerivAt (Iic_mem_nhds h)
  · exact ((hl h.le).union (hr h.ge)).hasDerivAt (by simp)
  · exact (hr h.le).hasDerivAt (Ici_mem_nhds h)

lemma absPow_deriv {p : ℝ} (hp : 2 ≤ p) (x : ℝ) :
    HasDerivAt (fun z : ℝ => |z|^p) (p * oddPow (p-1) x) x := by
  have hp' : 1 ≤ p := by linarith
  have hl (hx : x ≤ 0) : HasDerivWithinAt (fun z : ℝ => |z|^p)
      (p * oddPow (p-1) x) (Iic 0) x := by
    rw [oddPow_neg _ _ hx (by linarith)]
    have hd := ((hasDerivAt_id' x).neg).rpow_const (Or.inr hp')
    convert (hd.hasDerivWithinAt (s := Iic 0)).congr_of_mem (f₁ := fun z => |z|^p)
      (fun z hz => by simp only [abs_of_nonpos (show z ≤ 0 from hz),Pi.neg_apply]) hx using 1
    all_goals simp only [Pi.neg_apply] <;> ring
  have hr (hx : 0 ≤ x) : HasDerivWithinAt (fun z : ℝ => |z|^p)
      (p * oddPow (p-1) x) (Ici 0) x := by
    rw [oddPow_nonneg _ _ hx]
    exact (Real.hasDerivAt_rpow_const (x := x) (Or.inr hp')).hasDerivWithinAt.congr_of_mem
      (fun z hz => by rw [abs_of_nonneg (show 0 ≤ z from hz)]) hx
  rcases lt_trichotomy x 0 with h|h|h
  · exact (hl h.le).hasDerivAt (Iic_mem_nhds h)
  · exact ((hl h.le).union (hr h.ge)).hasDerivAt (by simp)
  · exact (hr h.le).hasDerivAt (Ici_mem_nhds h)

def slopeQ (p t : ℝ) := (1+t)^(p-1) + oddPow (p-1) (1-t)

lemma slopeQ_mono {p : ℝ} (hp : 2 ≤ p) : MonotoneOn (slopeQ p) (Ici 0) := by
  have hp' : 1 ≤ p-1 := by linarith
  have hd (x : ℝ) : HasDerivAt (slopeQ p)
      ((p-1) * ((1+x)^((p-1)-1) - |1-x|^((p-1)-1))) x := by
    have h₁ := ((hasDerivAt_id' x).const_add 1).rpow_const (Or.inr hp')
    have h₂ := (oddPow_deriv hp' (1-x)).comp x ((hasDerivAt_id' x).const_sub 1)
    convert h₁.fun_add h₂ using 1 <;> first | rfl | ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn
    (fun x _ => (hd x).hasDerivWithinAt)
  intro x hx
  have hx' : 0 ≤ x := interior_subset hx
  apply mul_nonneg (by linarith)
  exact sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg _)
    (abs_le.mpr ⟨by linarith,by linarith⟩) (by linarith))

def scalar (p x y : ℝ) := |x+y|^p + |x-y|^p

lemma scalar_hom {t : ℝ} (ht : 0 ≤ t) (p x y : ℝ) :
    scalar p (t*x) (t*y) = t^p * scalar p x y := by
  rw [scalar, scalar, ← mul_add, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg ht,
    Real.mul_rpow ht (abs_nonneg _), Real.mul_rpow ht (abs_nonneg _), mul_add]

lemma scalar_abs (p x y : ℝ) : scalar p |x| |y| = scalar p x y := by
  unfold scalar
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy]
  · rw [abs_of_nonneg hx, abs_of_nonpos hy, ← sub_eq_add_neg, sub_neg_eq_add, add_comm]
  · rw [abs_of_nonpos hx, abs_of_nonneg hy, show -x+y = -(x-y) by ring,
      show -x-y = -(x+y) by ring, abs_neg, abs_neg, add_comm]
  · rw [abs_of_nonpos hx, abs_of_nonpos hy, show -x + -y = -(x+y) by ring,
      show -x - -y = -(x-y) by ring, abs_neg, abs_neg]

lemma scalar_deriv {p a y : ℝ} (hp : 2 ≤ p) (ha : 0 < a) (hy : 0 < y) (v : ℝ) :
    HasDerivAt (fun t : ℝ => scalar p a t - v*t^p)
      (p * y^(p-1) * (slopeQ p (a/y) - v)) y := by
  have h₁ := (absPow_deriv hp (a+y)).comp y ((hasDerivAt_id' y).const_add a)
  have h₂ := (absPow_deriv hp (a-y)).comp y ((hasDerivAt_id' y).const_sub a)
  have h₃ := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hy.ne')).const_mul v
  convert (h₁.fun_add h₂).fun_sub h₃ using 1 <;> try rfl
  have h4 : oddPow (p-1) (a+y) = y^(p-1) * (1+a/y)^(p-1) := by
    rw [oddPow_nonneg _ _ (by linarith), ← Real.mul_rpow hy.le (by positivity)]
    congr 1
    field_simp
    ring
  have h5 : oddPow (p-1) (a-y) = -(y^(p-1) * oddPow (p-1) (1-a/y)) := by
    rw [← oddPow_mul hy, show y*(1-a/y) = -(a-y) by field_simp; ring]
    rcases le_total 0 (a-y) with h|h
    · rw [oddPow_nonneg _ _ h, oddPow_neg _ _ (by linarith) (by linarith), neg_neg, neg_neg]
    · rw [oddPow_neg _ _ h (by linarith), oddPow_nonneg _ _ (by linarith)]
  rw [slopeQ,h4,h5]
  ring

lemma tangent {p a b : ℝ} (hp : 2 ≤ p) (ha : 0 < a) (hb : 0 < b) (t : ℝ) (ht : 0 ≤ t) :
    scalar p a t - slopeQ p (a/b) * t^p ≤ scalar p a b - slopeQ p (a/b) * b^p := by
  let v := slopeQ p (a/b)
  let f (y : ℝ) := scalar p a y - v*y^p
  have hc : Continuous f := by
    have hp' : 0 ≤ p := by linarith
    unfold f scalar
    fun_prop
  rcases le_total t b with h|h
  · have hm : MonotoneOn f (Icc 0 b) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b) hc.continuousOn
        (f' := fun y => p * y^(p-1) * (slopeQ p (a/y) - v))
      · intro x hx
        rw [interior_Icc] at hx
        exact (scalar_deriv hp ha hx.1 v).hasDerivWithinAt
      intro x hx
      rw [interior_Icc] at hx
      have hx0 := hx.1
      apply mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hx0.le _))
      exact sub_nonneg.mpr (slopeQ_mono hp (by exact div_nonneg ha.le hb.le)
        (by exact div_nonneg ha.le hx0.le) (div_le_div_of_nonneg_left ha.le hx0 hx.2.le))
    exact hm ⟨ht,h⟩ ⟨hb.le, le_rfl⟩ h
  · have hm : AntitoneOn f (Ici b) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici b) hc.continuousOn
        (f' := fun y => p * y^(p-1) * (slopeQ p (a/y) - v))
      · intro x hx
        rw [interior_Ici] at hx
        exact (scalar_deriv hp ha (hb.trans hx) v).hasDerivWithinAt
      intro x hx
      rw [interior_Ici] at hx
      have hx0 := hb.trans hx
      apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (Real.rpow_nonneg hx0.le _))
      exact sub_nonpos.mpr (slopeQ_mono hp (by exact div_nonneg ha.le hx0.le)
        (by exact div_nonneg ha.le hb.le) (div_le_div_of_nonneg_left ha.le hb (le_of_lt hx)))
    exact hm self_mem_Ici h h

theorem supporting_form {p a b : ℝ} (hp : 2 ≤ p) (ha : 0 < a) (hb : 0 < b) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u*a^p + v*b^p = (a+b)^p + |a-b|^p ∧
      ∀ x y : ℝ, scalar p x y ≤ u * |x|^p + v * |y|^p := by
  let v := slopeQ p (a/b)
  let u := (scalar p a b - v*b^p) / a^p
  have hv : 2 ≤ v := by
    have hz : slopeQ p 0 = 2 := by norm_num [slopeQ,oddPow]
    rw [← hz]
    exact slopeQ_mono hp self_mem_Ici (div_nonneg ha.le hb.le) (div_nonneg ha.le hb.le)
  have hp' : 0 < p := by linarith
  have hap := Real.rpow_pos_of_pos ha p
  have he : u*a^p = scalar p a b - v*b^p := div_mul_cancel₀ _ hap.ne'
  have hu : 0 ≤ u := by
    apply nonneg_of_mul_nonneg_left _ hap
    rw [he]
    apply le_trans _ (tangent hp ha hb 0 le_rfl)
    simp [scalar,Real.zero_rpow hp'.ne',abs_of_pos ha]
    positivity
  refine ⟨u,v,hu,by linarith,?_,?_⟩
  · rw [he, sub_add_cancel, scalar, abs_of_pos (add_pos ha hb)]
  intro x y
  rw [← scalar_abs]
  rcases (abs_nonneg x).eq_or_lt with hx|hx
  · rw [← hx,scalar,zero_add,zero_sub,abs_neg,abs_abs,Real.zero_rpow hp'.ne',mul_zero,zero_add,
      ← two_mul]
    exact mul_le_mul_of_nonneg_right hv (Real.rpow_nonneg (abs_nonneg _) _)
  let t := a / |x|
  have ht : 0 < t := div_pos ha hx
  have htx : t * |x| = a := div_mul_cancel₀ _ hx.ne'
  have ht' := tangent hp ha hb (t * |y|) (mul_nonneg ht.le (abs_nonneg y))
  change scalar p a (t * |y|) - v * (t * |y|)^p ≤ scalar p a b - v*b^p at ht'
  rw [← he, ← htx, scalar_hom ht.le, Real.mul_rpow ht.le (abs_nonneg y),
    Real.mul_rpow ht.le hx.le] at ht'
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos ht p)
  linarith

end EC2.Hanner
