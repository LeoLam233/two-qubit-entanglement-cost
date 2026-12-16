import EC2.WPolygon
import EC2.WHollow
import EC2.WLower

/-!
# Construction of a common-concurrence ensemble

If the largest length dominates, assign the other three a negative sign
before hollowing the difference between the spin form and the norm form.
Otherwise the closed polygon directly gives zero concurrence.  Four
columns suffice and no division by a possibly zero norm is used.
-/
noncomputable section
open scoped Matrix ComplexConjugate
open Matrix Finset
set_option backward.isDefEq.respectTransparency false
namespace EC2.Wootters
open ConcurrenceAlgebra ConcurrenceReduction

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def realGram (Z : Matrix (Fin 4) ι ℂ) : Matrix ι ι ℝ :=
  (Zᴴ * Z).map Complex.re

lemma realGram_trace {ρ : MState (Q × Q)} {Z : Matrix (Fin 4) ι ℂ}
    (hZ : Z * Zᴴ = (qubitHermitian ρ).mat) : (realGram Z).trace = 1 := by
  have ht : (qubitHermitian ρ).trace = 1 := by
    change (ρ.M.reindex qubitIndexEquiv.symm).trace = 1
    rw [HermitianMat.trace_reindex, ρ.tr]
  rw [HermitianMat.trace_eq_re_trace, ← hZ, Matrix.trace_mul_comm] at ht
  simpa [realGram, Matrix.trace, Matrix.diag, Complex.re_sum] using ht

lemma realGram_turn (Z : Matrix (Fin 4) ι ℂ) (R : Matrix ι ι ℝ) :
    realGram (Z * complexify R) = turn (realGram Z) R := by
  have he : (Z * complexify R)ᴴ * (Z * complexify R) =
      (complexify R)ᴴ * (Zᴴ * Z) * complexify R := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [realGram, he]
  ext i j
  change _ = (Rᵀ * (Zᴴ * Z).map Complex.re * R) i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Complex.re_sum, Matrix.conjTranspose_apply,
    complexify_apply, Matrix.transpose_apply, Complex.star_def, Complex.conj_ofReal,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero]

lemma real_diag_turn (d : ι → ℝ) (R : Matrix ι ι ℝ) :
    turn (diagonal (fun i => (d i : ℂ))) (complexify R) =
      complexify (turn (diagonal d) R) := by
  ext i j
  simp only [complexify_apply, turn_entry, Complex.ofReal_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : l = k <;> simp [h]

lemma equalize_signed (Z : Matrix (Fin 4) ι ℂ) (ht : (realGram Z).trace = 1)
    (d : ι → ℝ) (hd : pair Z = diagonal (fun i => (d i : ℂ)))
    (c : ℝ) (hc : ∑ i, d i = c) :
    ∃ R ∈ Matrix.unitaryGroup ι ℂ, ∀ i,
      pair (Z * R) i i = ((c * realGram (Z * R) i i : ℝ) : ℂ) := by
  let S : Matrix ι ι ℝ := diagonal d - c • realGram Z
  have hs : S.trace = 0 := by
    unfold S
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_diagonal,
      ht, hc, smul_eq_mul, mul_one, sub_self]
  obtain ⟨R,hR,hzero⟩ := hollow S hs
  refine ⟨complexify R, complexify_mem hR, ?_⟩
  intro i
  rw [pair_mul, hd, real_diag_turn, realGram_turn, complexify_apply]
  congr 1
  have he := hzero i
  simp only [turn, S, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_eq_zero] at he
  exact he

def colVector (Z : Matrix (Fin 4) ι ℂ) (i : ι) : Q × Q → ℂ :=
  fun p => Z (qubitIndexEquiv.symm p) i

lemma realGram_diag (Z : Matrix (Fin 4) ι ℂ) (i : ι) :
    realGram Z i i = vectorWeight (colVector Z i) := by
  unfold vectorWeight colVector
  rw [Equiv.sum_comp qubitIndexEquiv.symm (fun k => Complex.normSq (Z k i))]
  simp only [realGram, Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.re_sum, Complex.ofReal_re]

lemma homogeneous_cost (Z : Matrix (Fin 4) ι ℂ) (i : ι) :
    realGram Z i i * (pureConcurrence (conditionalKet (colVector Z i)) : ℝ) =
      ‖pair Z i i‖ := by
  rw [realGram_diag, weighted_conditional_pureConcurrence, pair_diag, norm_mul]
  norm_num
  <;> rfl

lemma common_factor (ρ : MState (Q × Q)) :
    let c := spectralConcurrence (qubitHermitian ρ)
    ∃ Z : Mat4, Z * Zᴴ = (qubitHermitian ρ).mat ∧
      ∀ i, ‖pair Z i i‖ = realGram Z i i * c := by
  let H := qubitHermitian ρ
  let X := H.sqrt.mat
  have hg : X * Xᴴ = H.mat := by
    unfold X
    rw [H.sqrt.H.eq, H.sqrt_sq (H_nonneg ρ)]
  obtain ⟨U,hU,d,hd0,ho,hd⟩ := takagi _ (pair_symm X)
  have hspec := formula_of_factor H (H_nonneg ρ) X hg U hU d hd0 ho hd
  let Y := X*U
  have hY : Y * Yᴴ = H.mat := (gram_unitary X hU).trans hg
  have hy : pair Y = diagonal (fun i => (d i : ℂ)) := (pair_mul X U).trans hd
  change ∃ Z : Mat4, Z * Zᴴ = H.mat ∧
    ∀ i, ‖pair Z i i‖ = realGram Z i i * spectralConcurrence H
  rw [hspec]
  rcases le_total (2*d 0) (∑ i, d i) with hc|hc
  · rw [max_eq_left (sub_nonpos.mpr hc)]
    obtain ⟨V,hV,hdiag⟩ := hollow_complex d hd0 ho hc
    refine ⟨Y*V,(gram_unitary Y hV).trans hY,fun i => ?_⟩
    rw [pair_mul, hy, hdiag i, norm_zero, mul_zero]
  · rw [max_eq_right (sub_nonneg.mpr hc)]
    let D : Fin 4 → ℂ := ![1, Complex.I, Complex.I, Complex.I]
    let b : Fin 4 → ℝ := ![d 0, -d 1, -d 2, -d 3]
    have hdU := unitary_diag D (by intro i; fin_cases i <;> simp [D])
    let Z := Y * diagonal D
    have hZ : Z * Zᴴ = H.mat := (gram_unitary Y hdU).trans hY
    have hpair : pair Z = diagonal (fun i => (b i : ℂ)) := by
      unfold Z
      rw [pair_mul, hy, turn_diag_diag]
      congr 1
      funext i
      fin_cases i <;> simp [D,b,Complex.I_sq]
    have hsum : (∑ i, b i) = 2*d 0 - ∑ i, d i := by
      simp [b, Fin.sum_univ_four]; ring
    obtain ⟨V,hV,hbal⟩ := equalize_signed Z (realGram_trace (ρ := ρ) hZ) b hpair _ hsum
    refine ⟨Z*V,(gram_unitary Z hV).trans hZ,fun i => ?_⟩
    have hw : 0 ≤ realGram (Z*V) i i := by rw [realGram_diag]; exact vectorWeight_nonneg _
    rw [hbal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hc) hw), mul_comm]

lemma common_ensemble (ρ : MState (Q × Q)) :
    ∃ e : PEnsemble (Q × Q) (Fin 4), Ensemble.mix (Ensemble.toMEnsemble e) = ρ ∧
      ∀ i, (e.distr i : ℝ) ≠ 0 →
        (pureConcurrence (e.states i) : ℝ) = spectralConcurrence (qubitHermitian ρ) := by
  obtain ⟨Z,hZ,hcost⟩ := common_factor ρ
  let e : PEnsemble (Q × Q) (Fin 4) :=
    ⟨fun i => conditionalKet (colVector Z i), ProbDistribution.mk' (fun i => realGram Z i i)
      (by intro i; rw [realGram_diag]; exact vectorWeight_nonneg _)
      (realGram_trace (ρ := ρ) hZ)⟩
  refine ⟨e,?_,?_⟩
  · apply MState.ext_m
    ext x y
    obtain ⟨i,rfl⟩ := qubitIndexEquiv.surjective x
    obtain ⟨j,rfl⟩ := qubitIndexEquiv.surjective y
    rw [Ensemble.mix_of, Matrix.sum_apply]
    change _ = (qubitHermitian ρ).mat i j
    rw [← hZ, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.smul_apply, Complex.real_smul, Matrix.conjTranspose_apply, Complex.star_def]
    change ((realGram Z k k : ℝ) : ℂ) * (MState.pure (conditionalKet (colVector Z k))).m
      (qubitIndexEquiv i) (qubitIndexEquiv j) = _
    rw [realGram_diag, weighted_conditionalKet_entry]
    simp [colVector]
  · intro i hi
    exact mul_left_cancel₀ (show realGram Z i i ≠ 0 from hi)
      ((homogeneous_cost Z i).trans (hcost i))

end EC2.Wootters
