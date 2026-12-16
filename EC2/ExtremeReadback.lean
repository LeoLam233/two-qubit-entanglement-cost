import EC2.ConcurrenceFull
import EC2.Wootters
import Mathlib.Tactic.Module

/-! Finite (not just closed) convex hull reduction.
The directions of chords passing properly through a point form a subspace.
At either maximal endpoint of any such chord this subspace loses dimension. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
namespace EC2.Chord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S : Set E} {x y z u v : E}

private def Step (S : Set E) (x v : E) : Prop := ∃ t : ℝ, 0 < t ∧ x + t • v ∈ S

private lemma Step.scale (h : Step S x v) {a : ℝ} (ha : 0 < a) :
    Step S x (a • v) := by
  obtain ⟨t,ht,h⟩ := h
  refine ⟨t/a,div_pos ht ha,?_⟩
  rwa [smul_smul,div_mul_cancel₀ _ ha.ne']

private lemma Step.zero (hx : x ∈ S) : Step S x 0 :=
  ⟨1,one_pos,by simpa⟩

private lemma Step.add (hS : Convex ℝ S) (hu : Step S x u) (hv : Step S x v) :
    Step S x (u+v) := by
  obtain ⟨a,ha,h₁⟩ := hu
  obtain ⟨b,hb,h₂⟩ := hv
  have hn : a+b ≠ 0 := by positivity
  have hs : b/(a+b) + a/(a+b) = 1 := by field_simp;ring
  have h := hS h₁ h₂ (by positivity : 0 ≤ b/(a+b)) (by positivity) hs
  refine ⟨a*b/(a+b),by positivity,?_⟩
  rw [smul_add,smul_add,smul_smul,smul_smul,add_add_add_comm,← add_smul,hs,one_smul,
    show b/(a+b)*a=a*b/(a+b) by ring,show a/(a+b)*b=a*b/(a+b) by ring,
    ← smul_add] at h
  exact h

private lemma Step.transfer {a b : ℝ} (hS : Convex ℝ S) (hz : z ∈ S)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1) (he : a • y + b • z = x)
    (h : Step S y v) : Step S x v := by
  obtain ⟨t,ht,h⟩ := h
  have ht' := hS h hz ha.le hb.le hab
  rw [smul_add,smul_smul,add_right_comm,he] at ht'
  exact ⟨a*t,mul_pos ha ht,ht'⟩

private def directions (hS : Convex ℝ S) (hx : x ∈ S) : Submodule ℝ E where
  carrier := {v | Step S x v ∧ Step S x (-v)}
  zero_mem' := ⟨Step.zero hx,by rw [neg_zero]; exact Step.zero hx⟩
  add_mem' := by
    intro u v hu hv
    refine ⟨Step.add hS hu.1 hv.1,?_⟩
    rw [neg_add]
    exact Step.add hS hu.2 hv.2
  smul_mem' := by
    intro a v hv
    rcases lt_trichotomy a 0 with h|h|h
    · refine ⟨?_,?_⟩
      · simpa only [neg_smul,smul_neg,neg_neg] using hv.2.scale (neg_pos.mpr h)
      · simpa only [neg_smul] using hv.1.scale (neg_pos.mpr h)
    · rw [h,zero_smul]
      exact ⟨Step.zero hx,by rw [neg_zero]; exact Step.zero hx⟩
    · exact ⟨hv.1.scale h,by rw [← smul_neg];exact hv.2.scale h⟩

private lemma max_step (hS : IsCompact S) (hv : v ≠ 0) (h : Step S x v) :
    ∃ a : ℝ, 0 < a ∧ x + a • v ∈ S ∧ ¬ Step S (x+a • v) v := by
  obtain ⟨t,ht,hx⟩ := h
  let T := {r : ℝ | 0 ≤ r ∧ x + r • v ∈ S}
  have ht' : t ∈ T := ⟨ht.le,hx⟩
  obtain ⟨C,hC⟩ := hS.isBounded.exists_norm_le
  have hT : IsCompact T := by
    apply (isCompact_Icc (a := 0) (b := (C + ‖x‖)/‖v‖)).of_isClosed_subset
    · exact isClosed_Ici.inter (hS.isClosed.preimage (show Continuous (fun r : ℝ => x+r • v) by fun_prop))
    intro r hr
    refine ⟨hr.1,(le_div_iff₀ (norm_pos_iff.mpr hv)).mpr ?_⟩
    calc
      r * ‖v‖ = ‖r • v‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.1]
      _ = ‖(x+r • v)-x‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖x+r • v‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ _ := by gcongr;exact hC _ hr.2
  obtain ⟨a,ha,hm⟩ := hT.exists_isMaxOn ⟨t,ht'⟩ continuousOn_id
  have hp : 0 < a := ht.trans_le (hm ht')
  refine ⟨a,hp,ha.2,?_⟩
  rintro ⟨b,hb,hb'⟩
  have he : a+b ∈ T := ⟨by positivity,by rwa [add_smul,← add_assoc]⟩
  exact (not_le_of_gt (lt_add_of_pos_right a hb)) (hm he)

private lemma descent (hS : Convex ℝ S) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x ∈ openSegment ℝ y z) (hv : v ∈ directions hS hx) (hn : ¬ Step S y v) :
    directions hS hy < directions hS hx := by
  obtain ⟨a,b,ha,hb,hab,he⟩ := hxy
  refine lt_of_le_not_ge ?_ (fun h => hn (h hv).1)
  intro w hw
  exact ⟨Step.transfer hS hz ha hb hab he hw.1,Step.transfer hS hz ha hb hab he hw.2⟩

variable [FiniteDimensional ℝ E]

/-- Every compact convex subset of a finite-dimensional real normed space
is the convex hull of its extreme points, without using a closure. -/
theorem hull_extreme (hS : Convex ℝ S) (hc : IsCompact S) :
    convexHull ℝ (S.extremePoints ℝ) = S := by
  refine Set.Subset.antisymm (convexHull_min extremePoints_subset hS) ?_
  intro x hx
  generalize hn : Module.finrank ℝ (directions hS hx) = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases he : x ∈ S.extremePoints ℝ
    · exact subset_convexHull ℝ _ he
    change ¬ (x ∈ S ∧ ∀ ⦃y⦄, y ∈ S → ∀ ⦃z⦄, z ∈ S → x ∈ openSegment ℝ y z → y = x) at he
    have hf : ¬ (∀ y, y ∈ S → ∀ z, z ∈ S → x ∈ openSegment ℝ y z → y = x) :=
      fun H => he ⟨hx,fun y hy z hz h => H y hy z hz h⟩
    push Not at hf
    obtain ⟨y,hy,z,hz,⟨a,b,ha,hb,hab,heq⟩,hne⟩ := hf
    let v := y - z
    have hp : x + b • v = y := by
      rw [← heq,show a = 1-b by linarith]
      unfold v
      module
    have hm : x + a • (-v) = z := by
      rw [← heq,show b = 1-a by linarith]
      unfold v
      module
    have hv : v ≠ 0 := fun h => hne (by rw [h,smul_zero,add_zero] at hp; exact hp.symm)
    have hu : Step S x v := ⟨b,hb,by rwa [hp]⟩
    have hw : Step S x (-v) := ⟨a,ha,by rwa [hm]⟩
    obtain ⟨p,hp',hy',hu'⟩ := max_step hc hv hu
    obtain ⟨q,hq',hz',hw'⟩ := max_step hc (neg_ne_zero.mpr hv) hw
    have hn' : p+q ≠ 0 := by positivity
    have hs : q/(p+q) + p/(p+q) = 1 := by field_simp;ring
    have hs' : x ∈ openSegment ℝ (x+p • v) (x+q • (-v)) := by
      refine ⟨q/(p+q),p/(p+q),by positivity,by positivity,hs,?_⟩
      rw [smul_add,smul_add,smul_smul,smul_smul,add_add_add_comm,← add_smul,hs,one_smul,
        smul_neg,show q/(p+q)*p=p/(p+q)*q by ring,add_neg_cancel,add_zero]
    have hy'' := Submodule.finrank_lt_finrank_of_lt
      (descent hS hx hy' hz' hs' ⟨hu,hw⟩ hu')
    have hz'' := Submodule.finrank_lt_finrank_of_lt
      (descent hS hx hz' hy' (by rw [openSegment_symm];exact hs') ⟨hw,by simpa using hu⟩ hw')
    rw [hn] at hy'' hz''
    exact (convex_convexHull ℝ _).openSegment_subset (ih _ hy'' hy' rfl)
      (ih _ hz'' hz' rfl) hs'

end EC2.Chord

namespace EC2.Closed
open ConcurrenceReduction

theorem fixedSlice_hull :
    convexHull ℝ (fixedSlice.extremePoints ℝ) = fixedSlice :=
  Chord.hull_extreme convex_fixedSlice isCompact_fixedSlice


/-- The exact finite decomposition and both inequalities in the prose
following (22), on the actual fixed-axis slice. -/
theorem finite_slice_reduction (H : HermitianMat (Fin 4) ℂ) (h : H ∈ fixedSlice) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (Z : ι → HermitianMat (Fin 4) ℂ)
      (hz : ∀ i, Z i ∈ fixedSlice.extremePoints ℝ),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∑ i, w i • Z i) = H ∧
      concurrence (sliceState H h) ≤ ∑ i, w i * concurrence (sliceState (Z i) (hz i).1) ∧
      (∑ i, w i * concurrence (sliceState (Z i) (hz i).1)) ≤ ∑ i, w i * sliceWitness (Z i) ∧
      (∑ i, w i * sliceWitness (Z i)) = sliceWitness H := by
  obtain ⟨ι,f,w,Z,hw,hs,hz,he⟩ := mem_convexHull_iff_exists_fintype.mp
    (show H ∈ convexHull ℝ (fixedSlice.extremePoints ℝ) by rwa [fixedSlice_hull])
  refine ⟨ι,f,w,Z,hz,hw,hs,he,?_,?_,?_⟩
  · have ht := (convexOn_spectralConcurrence wootters_spectral).map_sum_le
      (fun i _ => hw i) hs (fun i _ => (hz i).1)
    rw [he] at ht
    simpa only [concurrence_sliceState wootters_spectral,smul_eq_mul] using ht
  · apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw i)
    rcases extreme_fixedSlice_rank_or_zero (Z i) (hz i) with hi|⟨h1,h2⟩
    · exact fixedSlice_rank_two_concurrence _ (hz i).1 hi
    rw [fixedSlice_zero_concurrence _ (hz i).1 h1 h2]
    change 0 ≤ 2 * (signCoordinates (Z i) 0 + signCoordinates (Z i) 1)
    rw [h1,h2]
    norm_num
  · rw [← he,map_sum]
    simp only [map_smul,smul_eq_mul]

end EC2.Closed
