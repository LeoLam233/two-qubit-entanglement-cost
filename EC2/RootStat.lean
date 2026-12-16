import EC2.EntropyMatrixAlgebra
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

noncomputable section
open Matrix Finset
open scoped Matrix ComplexConjugate
set_option backward.isDefEq.respectTransparency false
namespace EC2

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
/-- A finite-dimensional padded characteristic polynomial; multiplying
by any power of X has no effect on a root statistic vanishing at zero. -/
def rootStat (p : Polynomial ℂ) (f : ℝ → ℝ) :=
  (p.roots.map (fun x => f x.re)).sum

open Polynomial in
lemma rootStat_pad (p : Polynomial ℂ) (hp : p ≠ 0) (m : ℕ)
    (f : ℝ → ℝ) (hf : f 0 = 0) : rootStat (X^m*p) f = rootStat p f := by
  unfold rootStat
  rw [roots_mul (mul_ne_zero (pow_ne_zero m X_ne_zero) hp), roots_X_pow,
    Multiset.map_add, Multiset.sum_add]
  suffices h : (Multiset.map (fun x : ℂ => f x.re) (m • {0} : Multiset ℂ)).sum = 0 by rw [h,zero_add]
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul,Multiset.map_add,Multiset.sum_add,ih];simp [hf]

lemma rootStat_diag (d : ι → ℝ) (f : ℝ → ℝ) :
    rootStat (diagonal (fun i => (d i : ℂ))).charpoly f = ∑ i, f (d i) := by
  unfold rootStat
  rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
  · simp [Multiset.map_map, Function.comp_def, Finset.sum_map_val]
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

lemma rootStat_swap (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ)
    (f : ℝ → ℝ) (hf : f 0 = 0) :
    rootStat (A*B).charpoly f = rootStat (B*A).charpoly f := by
  rw [← rootStat_pad _ (charpoly_monic (A*B)).ne_zero (Fintype.card κ) f hf,
    Matrix.charpoly_mul_comm', rootStat_pad _ (charpoly_monic (B*A)).ne_zero _ f hf]

end EC2
