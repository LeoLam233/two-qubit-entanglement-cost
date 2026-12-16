import EC2.HLimit

/-!
The finite-strip identity, before Fubini. On a fixed line the integral
of a translated difference reduces to the difference of the two end
intervals. The formula is oriented, so it also works at a negative offset.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set Topology Matrix
open scoped Matrix
namespace EC2.Hanner

lemma affine_intervals {f : ℝ → ℝ} (hf : ∀ x y, IntervalIntegrable f volume x y)
    (a b s : ℝ) {v : ℝ} (hv : v ≠ 0) :
    IntervalIntegrable (fun c => f (v*c + s)) volume a b := by
  have h : IntervalIntegrable (fun x => f (x+s)) volume (v*a) (v*b) := by
    simpa using (hf (v*a+s) (v*b+s)).comp_add_right s
  simpa only [mul_div_cancel_left₀ _ hv] using h.comp_mul_left (c := v)

lemma shift_interval {f : ℝ → ℝ} (hf : ∀ x y, IntervalIntegrable f volume x y)
    (C s : ℝ) {v : ℝ} (hv : v ≠ 0) :
    (∫ c in -C..C, (f (v*c+s) - f (v*c))) =
      ∫ u in 0..s, (f (u+v*C) - f (u+v*(-C))) / v := by
  have h₁ := affine_intervals hf (-C) C s hv
  have h₂ : IntervalIntegrable (fun c => f (v*c)) volume (-C) C := by
    simpa using affine_intervals hf (-C) C 0 hv
  have h₃ (w : ℝ) : IntervalIntegrable (fun u => f (u+w)) volume 0 s :=
    by simpa using (hf (0+w) (s+w)).comp_add_right w
  rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_comp_mul_add f hv,
    intervalIntegral.integral_comp_mul_left f hv, intervalIntegral.integral_div,
    intervalIntegral.integral_sub (h₃ _) (h₃ _),intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_comp_add_right,zero_add,zero_add,add_comm s,add_comm s,
    ← smul_sub,intervalIntegral.integral_interval_sub_interval_comm' (hf (v*(-C)+s) (v*C+s))
      (hf (v*(-C)) (v*C)) (hf _ _)]
  simp only [smul_eq_mul]
  ring

variable {n : Type} [Fintype n] [DecidableEq n] {A B : Mat n}

lemma potential_interval (hu : IsUnit A) (F : Mat n) (a b : ℝ) :
    IntervalIntegrable (fun c => potential (F + c • A)) volume a b := by
  obtain ⟨r,hr⟩ := factors_exist hu F
  have h : IntervalIntegrable (fun c => Real.log ‖(-A).det‖ + ∑ i, logAt (r i) c)
      volume a b := intervalIntegrable_const.add
    (by simpa only [← Finset.sum_apply] using (IntervalIntegrable.sum Finset.univ fun i _ => logAt_interval (r i) a b))
  apply h.congr_ae
  apply ae_restrict_of_ae
  filter_upwards [ae_no_roots r] with c hc
  exact (hr.log hu hc.1).symm

def halfCurve (A B : Mat n) (s v c : ℝ) :=
  potential (s • A + v • (c • A+B)) - potential (v • (c • A+B))

def ends (A B : Mat n) (C v u : ℝ) :=
  (potential (u • A + v • (C • A + B)) - potential (u • A + v • ((-C) • A + B))) / v

lemma halfCurve_eq (A B : Mat n) (s v c : ℝ) : halfCurve A B s v c =
    potential (v • B + (v*c+s) • A) - potential (v • B + (v*c) • A) := by
  simp only [halfCurve,smul_add,smul_smul,add_smul]
  congr 2 <;> abel

lemma ends_eq (A B : Mat n) (C v u : ℝ) : ends A B C v u =
    (potential (v • B + (u+v*C) • A) - potential (v • B + (u+v*(-C)) • A)) / v := by
  simp only [ends,smul_add,smul_smul,add_smul]
  congr 3 <;> abel

lemma halfCurve_interval (ha : IsUnit A) (B : Mat n) (C s : ℝ) {v : ℝ} (hv : v ≠ 0) :
    IntervalIntegrable (halfCurve A B s v) volume (-C) C := by
  have hf := potential_interval ha (v • B)
  have h₁ := affine_intervals hf (-C) C s hv
  have h₂ := affine_intervals hf (-C) C 0 hv
  simp only [add_zero] at h₂
  exact (h₁.sub h₂).congr (fun c _ => (halfCurve_eq _ _ _ _ _).symm)

lemma ends_interval (ha : IsUnit A) (B : Mat n) (C s v : ℝ) :
    IntervalIntegrable (ends A B C v) volume 0 s := by
  have hf (w : ℝ) : IntervalIntegrable
      (fun u => potential (v • B + (u+w) • A)) volume 0 s :=
    by simpa using (potential_interval ha (v • B) (0+w) (s+w)).comp_add_right w
  apply (((hf (v*C)).sub (hf (v*(-C)))).div_const v).congr
  exact fun u _ => (ends_eq _ _ _ _ _).symm

lemma halfCurve_ends (ha : IsUnit A) (B : Mat n) (C s : ℝ) {v : ℝ} (hv : v ≠ 0) :
    (∫ c in -C..C, halfCurve A B s v c) = ∫ u in 0..s, ends A B C v u := by
  simp_rw [halfCurve_eq,ends_eq]
  exact shift_interval (potential_interval ha (v • B)) C s hv

lemma curve_strip (ha : IsUnit A) (B : Mat n) (C s : ℝ) {v : ℝ} (hv : v ≠ 0) :
    (∫ c in -C..C, curve (c • A+B) (s • A) v) =
      ∫ u in 0..s, edge (C • A+B) (u • A) v - edge ((-C) • A+B) (u • A) v := by
  have h₁ (c : ℝ) : curve (c • A+B) (s • A) v =
      halfCurve A B s v c + halfCurve A B s (-v) c := by
    unfold curve halfCurve
    ring
  have h₂ (u : ℝ) : edge (C • A+B) (u • A) v - edge ((-C) • A+B) (u • A) v =
      ends A B C v u + ends A B C (-v) u := by
    unfold edge ends
    rw [div_neg]
    ring
  simp_rw [h₁,h₂]
  rw [intervalIntegral.integral_add (halfCurve_interval ha B C s hv)
      (halfCurve_interval ha B C s (neg_ne_zero.mpr hv)),
    intervalIntegral.integral_add (ends_interval ha B C s v) (ends_interval ha B C s (-v)),
    halfCurve_ends ha B C s hv,halfCurve_ends ha B C s (neg_ne_zero.mpr hv)]

end EC2.Hanner
