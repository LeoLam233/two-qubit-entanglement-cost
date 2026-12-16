import EC2.WTakagi

/-!
# The vanishing-concurrence branch

Four ordered nonnegative lengths have closing phases when the largest
does not exceed the sum of the other three.  The phases and a normalized
Walsh matrix then give a hollow complex symmetric congruence.
-/
noncomputable section
open scoped Matrix ComplexConjugate
open Matrix Finset
namespace EC2.Wootters

def arc (x : ℝ) : ℂ := (x : ℂ) + (Real.sqrt (1-x^2) : ℂ) * Complex.I

lemma arc_norm {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) : ‖arc x‖ = 1 := by
  have hh : 0 ≤ 1-x^2 := by nlinarith [hx.1, hx.2]
  have he : ‖arc x‖^2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [arc, ← sq, Real.sq_sqrt hh]
  nlinarith [norm_nonneg (arc x)]

lemma polygon_phases (d : Fin 4 → ℝ) (hd : ∀ i, 0 ≤ d i) (ho : Antitone d)
    (hc : 2 * d 0 ≤ ∑ i, d i) :
    ∃ u : Fin 4 → ℂ, (∀ i, ‖u i‖ = 1) ∧ ∑ i, (d i : ℂ) * (u i)^2 = 0 := by
  have h01 := ho (by decide : (0 : Fin 4) ≤ 1)
  have h12 := ho (by decide : (1 : Fin 4) ≤ 2)
  have h23 := ho (by decide : (2 : Fin 4) ≤ 3)
  rw [Fin.sum_univ_four] at hc
  let f := fun x => ‖(d 0 : ℂ) + (d 1 : ℂ) * arc x‖
  have hf : Continuous f := by unfold f arc; fun_prop
  have hm : f (-1) = d 0 - d 1 := by
    have hs : arc (-1) = -1 := by norm_num [arc]
    simp only [f, hs, mul_neg_one, ← sub_eq_add_neg, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h01)]
  have hp : f 1 = d 0 + d 1 := by
    have hs : arc 1 = 1 := by norm_num [arc]
    simp only [f, hs, mul_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (add_nonneg (hd 0) (hd 1))]
  obtain ⟨x,hx,hf'⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1)
    hf.continuousOn (show d 2 + d 3 ∈ Set.Icc (f (-1)) (f 1) by
      rw [hm,hp]; constructor <;> linarith)
  let z := (d 0 : ℂ) + (d 1 : ℂ) * arc x
  have hz : ‖z‖ = d 2 + d 3 := hf'
  obtain ⟨v0,hv0,he⟩ : ∃ v : ℂ, ‖v‖ = 1 ∧ z = ((d 2 + d 3 : ℝ) : ℂ) * v := by
    rw [← hz]
    by_cases h : z = 0
    · exact ⟨1,norm_one,by simp [h]⟩
    have ha : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h)
    exact ⟨z/(‖z‖:ℂ),by rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,
      div_self (norm_ne_zero_iff.mpr h)],(mul_div_cancel₀ _ ha).symm⟩
  obtain ⟨u,hu,hs⟩ := sqrt_phase (arc x) (arc_norm hx)
  obtain ⟨v,hv,ht⟩ := sqrt_phase (-v0) (by simp [hv0])
  refine ⟨![1,u,v,v], ?_, ?_⟩
  · intro i; fin_cases i <;> simp [hu,hv]
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ, Fin.succ_zero_eq_one]
    change (d 0 : ℂ) * 1^2 + (d 1 : ℂ) * u^2 +
      (d 2 : ℂ) * v^2 + (d 3 : ℂ) * v^2 = 0
    rw [hs,ht]
    push_cast at he
    unfold z at he
    linear_combination he

def walsh : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1/2,  1/2,  1/2,  1/2;
     1/2, -1/2,  1/2, -1/2;
     1/2,  1/2, -1/2, -1/2;
     1/2, -1/2, -1/2,  1/2]

lemma walsh_mem : walsh ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  have h₂ : (starRingEnd ℂ) 2 = 2 := by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [walsh, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply,
      Matrix.one_apply, Complex.star_def,h₂]

lemma walsh_square (i j : Fin 4) : (walsh i j)^2 = 1/4 := by
  fin_cases i <;> fin_cases j <;> norm_num [walsh]

lemma hollow_complex (d : Fin 4 → ℝ) (hd : ∀ i, 0 ≤ d i) (ho : Antitone d)
    (hc : 2 * d 0 ≤ ∑ i, d i) :
    ∃ U ∈ Matrix.unitaryGroup (Fin 4) ℂ,
      ∀ i, turn (diagonal (fun j => (d j : ℂ))) U i i = 0 := by
  obtain ⟨u,hu,hs⟩ := polygon_phases d hd ho hc
  refine ⟨diagonal u * walsh,
    (Matrix.unitaryGroup (Fin 4) ℂ).mul_mem (unitary_diag u hu) walsh_mem, ?_⟩
  intro i
  rw [turn_mul, turn_diag_diag]
  rw [turn,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  calc
    _ = (∑ j, (d j : ℂ) * u j ^ 2) * (1/4 : ℂ) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [← walsh_square j i]
      ring
    _ = 0 := by rw [hs,zero_mul]

end EC2.Wootters
