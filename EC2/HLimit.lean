import EC2.HLine

/-!
Continuity of the endpoint integral away from det(1−F)=0. The
subsequence argument keeps multiplicity information via the factorization
identity itself, without naming an ordering of roots at a collision.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set Topology Matrix
open scoped Matrix Matrix.Norms.L2Operator
namespace EC2.Hanner

variable {n : Type} [Fintype n] [DecidableEq n]

lemma inverse_cont {D : Mat n} (hD : IsUnit D) :
    ContinuousAt (fun X : Mat n => X⁻¹) D := by
  apply continuousAt_matrix_inv
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (((Matrix.isUnit_iff_isUnit_det _).mp hD).ne_zero)

lemma factors_limit {D F : Mat n} {A : ℕ → Mat n} {z : ℕ → n → ℂ} {r : n → ℂ}
    (h : ∀ k, Factors (A k) F (z k)) (ha : Tendsto A atTop (𝓝 D))
    (hz : Tendsto z atTop (𝓝 r)) : Factors D F r := by
  intro t
  have hl : Tendsto (fun k => (1-F-t • A k).det) atTop (𝓝 (1-F-t • D).det) :=
    (continuous_id.matrix_det.tendsto _).comp (tendsto_const_nhds.sub (ha.const_smul t))
  have hr : Tendsto (fun k => (-(A k)).det * ∏ i, (t-z k i)) atTop
      (𝓝 ((-D).det * ∏ i, (t-r i))) :=
    ((continuous_id.matrix_det.tendsto _).comp ha.neg).mul
      (tendsto_finsetProd _ fun i _ => tendsto_const_nhds.sub (tendsto_pi_nhds.mp hz i))
  exact tendsto_nhds_unique (hl.congr (fun k => h k t)) hr

lemma jump_limit [Nonempty n] {D F : Mat n} {A : ℕ → Mat n}
    (hD : IsUnit D) (hF : (1-F).det ≠ 0)
    (h : ∀ k, IsUnit (A k)) (ha : Tendsto A atTop (𝓝 D)) :
    Tendsto (fun k => jump (A k) F) atTop (𝓝 (jump D F)) := by
  choose z hz using fun k => factors_exist (h k) F
  have hu : Tendsto (fun k => ‖(A k)⁻¹ * (1-F)‖) atTop (𝓝 ‖D⁻¹*(1-F)‖) :=
    (((inverse_cont hD).tendsto.comp ha).mul tendsto_const_nhds).norm
  obtain ⟨C,hC⟩ := hu.bddAbove_range
  have hb (k : ℕ) : ‖(A k)⁻¹ * (1-F)‖ ≤ C := hC (mem_range_self k)
  have hb' (k : ℕ) : z k ∈ Metric.closedBall (0 : n → ℂ) C := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg
      ((norm_nonneg _).trans (hb k))]
    exact fun i => ((hz k).bound (h k) i).trans (hb k)
  apply Filter.tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨r,_,v,hv,hr⟩ := (isCompact_closedBall (0:n → ℂ) C).tendsto_subseq
    (x := fun k => z (u k)) (fun k => hb' (u k))
  let w : ℕ → ℕ := u ∘ v
  have hl : Factors D F r := factors_limit (fun k => hz (w k))
    (ha.comp (hu.comp hv.tendsto_atTop)) hr
  have hn (i : n) : r i ≠ 0 := by
    intro he
    have hh := hl.root i
    rw [he,zero_smul,sub_zero] at hh
    exact hF hh
  refine ⟨v, ?_⟩
  rw [jump_formula hl hD]
  simp_rw [fun k => jump_formula (hz k) (h k)]
  exact tendsto_finsetSum _ fun i _ => arc_continuous_seq (hn i) (tendsto_pi_nhds.mp hr i)

def Regular (A B : Mat n) : Prop :=
  A.IsHermitian ∧ B.IsHermitian ∧ ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → IsUnit (x • A + y • B)

variable {A B : Mat n}
lemma Regular.left (h : Regular A B) : IsUnit A := by
  simpa using h.2.2 1 0 (Or.inl one_ne_zero)
lemma Regular.right (h : Regular A B) : IsUnit B := by
  simpa using h.2.2 0 1 (Or.inr one_ne_zero)
lemma Regular.line (h : Regular A B) (c : ℝ) : IsUnit (c • A + B) := by
  simpa using h.2.2 c 1 (Or.inr one_ne_zero)
lemma Regular.line_herm (h : Regular A B) (c : ℝ) : (c • A + B).IsHermitian :=
  (h.1.smul (IsSelfAdjoint.all c)).add h.2.1
lemma Regular.swap (h : Regular A B) : Regular B A := by
  refine ⟨h.2.1,h.1,fun x y hy => ?_⟩
  rw [add_comm]
  exact h.2.2 _ _ hy.symm
lemma Regular.shear (h : Regular A B) (t : ℝ) : Regular (A+t • B) B := by
  refine ⟨h.1.add (h.2.1.smul (IsSelfAdjoint.all t)),h.2.1,fun x y hy => ?_⟩
  rw [smul_add,smul_smul,add_assoc,← add_smul]
  apply h.2.2
  by_cases hx : x = 0
  · right; simpa [hx] using hy.resolve_left (not_not.mpr hx)
  exact Or.inl hx

def radius (k : ℕ) := (k:ℝ)+1
lemma radius_pos (k : ℕ) : 0 < radius k := by unfold radius; positivity
lemma radius_limit : Tendsto radius atTop atTop :=
  tendsto_atTop_mono (f := fun k : ℕ => (k:ℝ)) (fun _ => le_add_of_nonneg_right zero_le_one)
    tendsto_natCast_atTop_atTop

lemma Regular.endpoints [Nonempty n] (h : Regular A B) (F : Mat n) (hu : (1-F).det ≠ 0) :
    Tendsto (fun k => jump (radius k • A+B) F - jump ((-radius k) • A+B) F)
      atTop (𝓝 (2 * jump A F)) := by
  have ht := radius_limit.inv_tendsto_atTop
  have hk (k : ℕ) : IsUnit (A + (radius k)⁻¹ • B) := by
    simpa using h.2.2 1 (radius k)⁻¹ (Or.inl one_ne_zero)
  have hk' (k : ℕ) : IsUnit (A + (-(radius k)⁻¹) • B) := by
    simpa using h.2.2 1 (-(radius k)⁻¹) (Or.inl one_ne_zero)
  have hm := jump_limit h.left hu hk
    (by simpa using tendsto_const_nhds (x := A) |>.add (ht.smul (tendsto_const_nhds (x := B))))
  have hm' := jump_limit h.left hu hk'
    (by simpa using tendsto_const_nhds (x := A) |>.add (ht.neg.smul (tendsto_const_nhds (x := B))))
  rw [two_mul]
  apply (hm.add hm').congr
  intro k
  have hne := (radius_pos k).ne'
  rw [← jump_scale _ _ (radius_pos k), smul_add,smul_inv_smul₀ hne,
    ← jump_scale (A + (-(radius k)⁻¹) • B) F (radius_pos k),smul_add,neg_smul,smul_neg,
    smul_inv_smul₀ hne,neg_smul,show -(radius k • A)+B = -(radius k • A + -B) by abel,
    jump_neg,sub_neg_eq_add]

end EC2.Hanner
