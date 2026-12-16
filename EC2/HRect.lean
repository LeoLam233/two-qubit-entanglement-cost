import EC2.HExtension
import EC2.RootStat
import EC2.Literature

/-!
Dilation of arbitrary finite rectangular complex matrices, including rank
deficiency and empty index types. The square has both Gram blocks, accounting
for a factor of two in every directional moment.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped Matrix
namespace EC2.Hanner
open Entropy

variable {r s : Type} [Fintype r] [Fintype s] [DecidableEq r] [DecidableEq s] {q : ℝ}

lemma square_stat (A : HermitianMat r ℂ) (q : ℝ) :
    stat q A = ∑ i, ((A^2).H.eigenvalues i)^(q/2) := by
  have he : (fun t : ℝ => |t|^q) = (fun t : ℝ => (t^2)^(q/2)) := by
    ext x
    rw [← sq_abs x,← Real.rpow_natCast_mul (abs_nonneg x)]
    norm_num
    rw [show 2*(q/2) = q by ring]
  rw [stat_trace,he,HermitianMat.cfc_comp_apply A (fun t : ℝ => t^2)
    (fun t => t^(q/2)),HermitianMat.cfc_pow,HermitianMat.trace_cfc_eq]

def dilation (X : Matrix r s ℂ) : HermitianMat (r ⊕ s) ℂ :=
  ⟨fromBlocks 0 X Xᴴ 0,Matrix.isHermitian_zero.fromBlocks rfl Matrix.isHermitian_zero⟩

lemma dilation_add (X Y : Matrix r s ℂ) : dilation X + dilation Y = dilation (X+Y) := by
  ext1
  simp [dilation,fromBlocks_add]

lemma dilation_sub (X Y : Matrix r s ℂ) : dilation X - dilation Y = dilation (X-Y) := by
  ext1
  simp [dilation,sub_eq_add_neg,fromBlocks_neg,fromBlocks_add]

lemma dilation_square (X : Matrix r s ℂ) :
    (dilation X ^ 2).mat = fromBlocks (X * Xᴴ) 0 0 (Xᴴ * X) := by
  rw [HermitianMat.mat_pow,sq]
  simp [dilation,fromBlocks_multiply]

lemma dilation_stat (X : Matrix r s ℂ) (hq : 2 ≤ q) :
    stat q (dilation X) = 2 * moment (gramSpectrum X) q := by
  let f := fun x : ℝ => x^(q/2)
  have hf : f 0 = 0 := Real.zero_rpow (by linarith)
  have ha := Matrix.isHermitian_mul_conjTranspose_self X
  have hb := Matrix.isHermitian_conjTranspose_mul_self X
  have hm : (∑ i, f (hb.eigenvalues i)) = ∑ i, f (ha.eigenvalues i) := by
    rw [sum_function_eigenvalues_eq_roots _ hb, sum_function_eigenvalues_eq_roots _ ha]
    exact rootStat_swap Xᴴ X f hf
  have h := ha.fromBlocks (by simp : (0 : Matrix r s ℂ)ᴴ = (0 : Matrix s r ℂ)) hb
  have he : (dilation X ^ 2).H.eigenvalues = h.eigenvalues := by
    apply (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff _ _).mpr
    exact congrArg Matrix.charpoly (dilation_square X)
  rw [square_stat,he,sum_function_eigenvalues_fromBlocks _ _ ha hb h f,hm,← two_mul]
  rfl

lemma dilation_mag (X : Matrix r s ℂ) (hq : 2 ≤ q) :
    mag q (dilation X) = (2:ℝ)^(1/q) * rectSchattenNorm X q := by
  have hp : 0 ≤ moment (gramSpectrum X) q :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (gramSpectrum_nonneg _ _) _
  rw [mag,dilation_stat X hq,Real.mul_rpow (by norm_num) hp]
  rfl

lemma rect_nonneg (X : Matrix r s ℂ) (q : ℝ) : 0 ≤ rectSchattenNorm X q :=
  Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (gramSpectrum_nonneg _ _) _) _

theorem rect_hanner_nonempty [Nonempty (r ⊕ s)] (X Y : Matrix r s ℂ) (hq : 2 ≤ q) :
    rectSchattenNorm (X+Y) q ^ q + rectSchattenNorm (X-Y) q ^ q ≤
      (rectSchattenNorm X q + rectSchattenNorm Y q)^q +
      |rectSchattenNorm X q - rectSchattenNorm Y q|^q := by
  have hp : 0 < q := by linarith
  have h := hermitian_hanner (dilation X) (dilation Y) hq
  have hu := Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (1/q)
  have he : ((2:ℝ)^(1/q))^q = 2 := by
    rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),one_div_mul_cancel hp.ne',Real.rpow_one]
  rw [dilation_add,dilation_sub,dilation_stat _ hq,dilation_stat _ hq,
    dilation_mag _ hq,dilation_mag _ hq,← mul_add ((2:ℝ)^(1/q)),← mul_sub,abs_mul,abs_of_pos hu,
    Real.mul_rpow hu.le (add_nonneg (rect_nonneg _ _) (rect_nonneg _ _)),
    Real.mul_rpow hu.le (abs_nonneg _),he] at h
  rw [rectSchattenNorm_rpow _ hp,rectSchattenNorm_rpow _ hp]
  linarith

end EC2.Hanner

namespace EC2
open Entropy

/-- The full complex finite rectangular Schatten–Hanner theorem. -/
theorem complex_rectangular_hanner : Literature.ComplexRectangularHanner := by
  intro r s _ _ _ _ X Y q hq
  cases isEmpty_or_nonempty (r ⊕ s) with
  | inr h => exact Hanner.rect_hanner_nonempty X Y hq
  | inl h =>
    haveI : IsEmpty r := Function.isEmpty (Sum.inl : r → r ⊕ s)
    have hp : 0 < q := by linarith
    simp [rectSchattenNorm,spectralNorm,moment,Real.zero_rpow hp.ne',
      Real.zero_rpow (inv_pos.mpr hp).ne']

end EC2
