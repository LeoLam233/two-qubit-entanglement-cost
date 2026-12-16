import EC2.HKernels
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
Characteristic polynomials of the lines. Complex roots are indexed with
their multiplicities, never merely as a set. No continuity of a global
choice or of an ordering of these roots is used.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set Topology Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator
namespace EC2.Hanner

abbrev Mat (n : Type) := Matrix n n ℂ
variable {n : Type} [Fintype n] [DecidableEq n]

def potential (X : Mat n) : ℝ := Real.log ‖(1-X).det‖

def Factors (D F : Mat n) (r : n → ℂ) : Prop :=
  ∀ t : ℂ, (1 - F - t • D).det = (-D).det * ∏ i, (t - r i)

lemma charpoly_factor (X : Mat n) :
    ∃ r : n → ℂ, ∀ t, X.charpoly.eval t = ∏ i, (t - r i) := by
  let l := X.charpoly.roots.toList
  have hs := IsAlgClosed.splits X.charpoly
  have hl : Fintype.card n = l.length := by
    rw [show l = X.charpoly.roots.toList from rfl,Multiset.length_toList,
      ← hs.natDegree_eq_card_roots,Matrix.charpoly_natDegree_eq_dim]
  let e : n ≃ Fin l.length := Fintype.equivFinOfCardEq hl
  refine ⟨fun i => l.get (e i), fun t => ?_⟩
  rw [hs.eval_eq_prod_roots_of_monic X.charpoly_monic,
    e.prod_comp (fun i => t-l.get i), ← Fin.prod_ofFn]
  have he : List.ofFn (fun i : Fin l.length => t-l.get i) = l.map (t - ·) := by
    exact List.ofFn_getElem_eq_map l (t - ·)
  rw [he]
  simp [l, ← Multiset.prod_coe, ← Multiset.map_coe]

lemma scalar_smul (t : ℂ) : Matrix.scalar n t = t • (1 : Mat n) := by
  rw [Matrix.smul_one_eq_diagonal]
  rfl

lemma det_line {D : Mat n} (hD : IsUnit D) (F : Mat n) (t : ℂ) :
    (1-F-t • D).det = (-D).det * (D⁻¹ * (1-F)).charpoly.eval t := by
  rw [Matrix.eval_charpoly,scalar_smul, ← Matrix.det_mul,
    Matrix.mul_sub, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_smul, Matrix.mul_one,
    ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hD),
    Matrix.one_mul]
  congr 1
  abel

theorem factors_exist {D : Mat n} (hD : IsUnit D) (F : Mat n) :
    ∃ r : n → ℂ, Factors D F r := by
  obtain ⟨r,hr⟩ := charpoly_factor (D⁻¹ * (1-F))
  refine ⟨r,fun t => ?_⟩
  rw [det_line hD,hr]

variable {D F : Mat n} {r : n → ℂ}
lemma Factors.root (h : Factors D F r) (i : n) : (1-F-r i • D).det = 0 := by
  rw [h]
  apply mul_eq_zero_of_right
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

lemma Factors.bound [Nonempty n] (h : Factors D F r) (hD : IsUnit D) (i : n) :
    ‖r i‖ ≤ ‖D⁻¹ * (1-F)‖ := by
  have ht := h.root i
  rw [det_line hD] at ht
  have hn : (-D).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hD.neg)
  apply spectrum.norm_le_norm_of_mem
  exact Matrix.mem_spectrum_of_isRoot_charpoly ((mul_eq_zero.mp ht).resolve_left hn)

lemma Factors.shift (h : Factors D F r) (u : ℝ) :
    Factors D (F + u • D) (fun i => r i - u) := by
  intro t
  rw [show 1-(F+u • D)-t • D = 1-F-(t+u) • D by
    rw [add_smul,Complex.coe_smul]; abel,h]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  ring

lemma eig_ne_zero (h : D.IsHermitian) (hu : IsUnit D) (i : n) : h.eigenvalues i ≠ 0 := by
  have hn : D.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  rw [h.det_eq_prod_eigenvalues] at hn
  exact fun hi => hn (Finset.prod_eq_zero (mem_univ i) (by simp [hi]))

lemma hermitian_det (h : D.IsHermitian) (t : ℂ) :
    (1-t • D).det = ∏ i, (1 - t * (h.eigenvalues i:ℂ)) := by
  by_cases ht : t = 0
  · simp [ht]
  have he : 1-t • D = t • (Matrix.scalar n t⁻¹ - D) := by
    rw [scalar_smul,smul_sub,smul_smul,mul_inv_cancel₀ ht,one_smul]
  rw [he,Matrix.det_smul, ← Matrix.eval_charpoly,h.charpoly_eq,
    Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,RCLike.ofReal_eq_complex_ofReal]
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [mul_sub,mul_inv_cancel₀ ht]

lemma hermitian_factors (h : D.IsHermitian) (hu : IsUnit D) (u : ℝ) :
    Factors D (u • D) (fun i => (((h.eigenvalues i)⁻¹ - u : ℝ):ℂ)) := by
  intro t
  have he : 1-u • D-t • D = 1-(t+u) • D := by rw [add_smul,Complex.coe_smul];abel
  rw [he,hermitian_det h,Matrix.det_neg,h.det_eq_prod_eigenvalues,
    ← Finset.card_univ,← Finset.prod_const,← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hn : (h.eigenvalues i:ℂ) ≠ 0 := by exact_mod_cast eig_ne_zero h hu i
  simp only [RCLike.ofReal_eq_complex_ofReal]
  push_cast
  field_simp
  ring

lemma real_spectral_factors (h : D.IsHermitian) (hu : IsUnit D) :
    Factors D 0 (fun i => ((h.eigenvalues i:ℂ))⁻¹) := by
  simpa using hermitian_factors h hu 0

lemma Factors.log (h : Factors D F r) (hD : IsUnit D) {t : ℝ}
    (ht : ∀ i, (t:ℂ) ≠ r i) :
    potential (F+t • D) = Real.log ‖(-D).det‖ + ∑ i, logAt (r i) t := by
  have hn : (-D).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hD.neg)
  have hf (i : n) (_ : i ∈ (univ : Finset n)) : ‖(t:ℂ)-r i‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ht i))
  rw [potential, ← sub_sub, ← Complex.coe_smul, h, norm_mul,norm_prod,
    Real.log_mul (norm_ne_zero_iff.mpr hn) (Finset.prod_ne_zero_iff.mpr hf),Real.log_prod hf]
  rfl

lemma ae_no_roots (r : n → ℂ) :
    ∀ᵐ t : ℝ, (∀ i, (t:ℂ) ≠ r i) ∧ (∀ i, ((-t:ℝ):ℂ) ≠ r i) := by
  have h : ∀ᵐ t : ℝ, ∀ i, t ≠ (r i).re ∧ t ≠ -(r i).re := by
    rw [ae_all_iff]
    intro i
    exact (Measure.ae_ne volume _).and (Measure.ae_ne volume _)
  filter_upwards [h] with t ht
  refine ⟨fun i he => (ht i).1 (by simpa using congrArg Complex.re he),fun i he => ?_⟩
  have h1 := congrArg Complex.re he
  simp at h1
  exact (ht i).2 (by linarith)

end EC2.Hanner
