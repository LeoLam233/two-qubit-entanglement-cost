import EC2.TraceDual
import EC2.ConcurrenceContinuity

/-!
Tests by unitaries show trace distance contracts under both partial traces.
This keeps the continuity estimate at dimension four, independent of n.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Matrix Kronecker
open Matrix
namespace EC2.Operational

variable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

theorem trDistance_eq_zero {ρ σ : MState a} :
    TrDistance ρ σ = 0 ↔ ρ = σ := by
  simp only [TrDistance, mul_eq_zero, show (1/(2:ℝ)) ≠ 0 by norm_num,
    false_or, Matrix.traceNorm_zero_iff, sub_eq_zero]
  exact ⟨MState.ext_m, fun h => by rw [h]⟩

theorem continuous_distance (σ : MState a) : Continuous (fun ρ => TrDistance ρ σ) := by
  have he : (fun ρ => TrDistance ρ σ) = fun ρ : MState a =>
      (1/2 : ℝ) * ((ρ.M - σ.M).cfc abs).trace := by
    funext ρ
    exact distance_trace ρ σ
  rw [he]
  exact continuous_const.mul (ConcurrenceReduction.continuous_hermitian_trace.comp
    ((HermitianMat.cfc_continuous continuous_abs).comp (by fun_prop)))

private lemma compact_lower {X : Type} [TopologicalSpace X] [CompactSpace X]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) (x : X)
    (h0 : ∀ y, 0 ≤ g y) (hz : ∀ y, g y = 0 → y = x)
    {r : ℝ} (hr : r < f x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : X, g y < δ → r ≤ f y := by
  let s := {y : X | f y ≤ r}
  have hc : IsCompact s := (isClosed_le hf continuous_const).isCompact
  rcases s.eq_empty_or_nonempty with hs|hs
  · refine ⟨1, one_pos, fun y _ => ?_⟩
    exact le_of_not_gt fun h => Set.notMem_empty y (hs ▸ (show y ∈ s from h.le))
  obtain ⟨y,hy,hmin⟩ := hc.exists_isMinOn hs hg.continuousOn
  have hne : y ≠ x := by
    rintro rfl
    exact hr.not_ge hy
  refine ⟨g y, lt_of_le_of_ne (h0 y) (Ne.symm (mt (hz y) hne)), fun z ht => ?_⟩
  exact le_of_not_gt fun h => ht.not_ge (hmin (show z ∈ s from h.le))

theorem trDistance_open_lower {f : MState a → ℝ} (hf : Continuous f)
    (σ : MState a) {r : ℝ} (hr : r < f σ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : MState a, TrDistance ρ σ < δ → r ≤ f ρ :=
  compact_lower hf (continuous_distance σ) σ (fun _ => distance_nonneg _ _)
    (fun _ => trDistance_eq_zero.mp) hr

lemma traceNorm_relabel_le (X : Matrix a a ℂ) (e : b ≃ a) :
    (X.submatrix e e).traceNorm ≤ X.traceNorm := by
  obtain ⟨U,hU⟩ := (dual_unitary (X.submatrix e e)).1
  let V : unitaryGroup a ℂ :=
    ⟨U.val.submatrix e.symm e.symm, Matrix.submatrix_equiv_mem_unitary.mpr U.2⟩
  apply (dual_unitary X).2
  refine ⟨V, ?_⟩
  rw [← hU]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.submatrix_apply]
  rw [← e.sum_comp (fun i => ∑ j, V.val i j * X j i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← e.sum_comp (fun j => V.val (e i) j * X j (e i))]
  simp [V]

theorem trDistance_relabel_le (ρ σ : MState a) (e : b ≃ a) :
    TrDistance (ρ.relabel e) (σ.relabel e) ≤ TrDistance ρ σ := by
  exact mul_le_mul_of_nonneg_left (traceNorm_relabel_le (ρ.m - σ.m) e) (by norm_num)

theorem traceNorm_right (X : Matrix (a × b) (a × b) ℂ) :
    X.traceRight.traceNorm ≤ X.traceNorm := by
  obtain ⟨U,hU⟩ := (dual_unitary X.traceRight).1
  apply (dual_unitary X).2
  refine ⟨Matrix.unitary_kron U (1 : unitaryGroup b ℂ), ?_⟩
  rw [← hU]
  congr 1
  change ((U.val ⊗ₖ (1 : Matrix b b ℂ)) * X).trace = _
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.one_apply, Matrix.traceRight,
    Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

theorem traceNorm_left (X : Matrix (a × b) (a × b) ℂ) :
    X.traceLeft.traceNorm ≤ X.traceNorm := by
  obtain ⟨U,hU⟩ := (dual_unitary X.traceLeft).1
  apply (dual_unitary X).2
  refine ⟨Matrix.unitary_kron (1 : unitaryGroup a ℂ) U, ?_⟩
  rw [← hU]
  congr 1
  change (((1 : Matrix a a ℂ) ⊗ₖ U.val) * X).trace = _
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.one_apply, Matrix.traceLeft,
    Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

theorem trDistance_right (ρ σ : MState (a × b)) :
    TrDistance ρ.traceRight σ.traceRight ≤ TrDistance ρ σ := by
  have he : ρ.traceRight.m - σ.traceRight.m = (ρ.m - σ.m).traceRight := by
    rw [Matrix.traceRight_sub]
    rfl
  rw [TrDistance, TrDistance, he]
  exact mul_le_mul_of_nonneg_left (traceNorm_right _) (by norm_num)

theorem trDistance_left (ρ σ : MState (a × b)) :
    TrDistance ρ.traceLeft σ.traceLeft ≤ TrDistance ρ σ := by
  have he : ρ.traceLeft.m - σ.traceLeft.m = (ρ.m - σ.m).traceLeft := by
    rw [Matrix.traceLeft_sub]
    rfl
  rw [TrDistance, TrDistance, he]
  exact mul_le_mul_of_nonneg_left (traceNorm_left _) (by norm_num)

theorem trDistance_AB (ρ σ : MState ((Q × a) × (Q × b))) :
    TrDistance (marginalAB ρ) (marginalAB σ) ≤ TrDistance ρ σ :=
  (trDistance_right _ _).trans (trDistance_relabel_le _ _ _)

theorem trDistance_aux (ρ σ : MState ((Q × a) × (Q × b))) :
    TrDistance (marginalAux ρ) (marginalAux σ) ≤ TrDistance ρ σ :=
  (trDistance_left _ _).trans (trDistance_relabel_le _ _ _)

end EC2.Operational
