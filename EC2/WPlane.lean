import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Elementary two-column transformations

The complex rotations include both real and purely imaginary off-diagonal
entries. They are used to extremize a real linear functional on a unitary
congruence orbit. The real instance is also used to hollow a traceless matrix.
-/
noncomputable section
open scoped Matrix ComplexConjugate
open Matrix Finset
set_option backward.isDefEq.respectTransparency false
namespace EC2.Wootters

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {K : Type} [RCLike K]

open scoped Matrix.Norms.Elementwise in
theorem unitary_compact (ι K : Type) [Fintype ι] [DecidableEq ι] [RCLike K] :
    IsCompact (Matrix.unitaryGroup ι K : Set (Matrix ι ι K)) := by
  apply (isCompact_closedBall (0 : Matrix ι ι K) 1).of_isClosed_subset
    (isClosed_unitary (R := Matrix ι ι K))
  intro U hU
  rw [Metric.mem_closedBall, dist_zero_right]
  exact entrywise_sup_norm_bound_of_unitary hU

/-- The common summands cancel when only a pair of slots is changed. -/
lemma sum_pair_le {f g : ι → ℝ} (i j : ι) (hij : i ≠ j)
    (h : ∀ k, k ≠ i → k ≠ j → f k = g k)
    (hs : ∑ k, f k ≤ ∑ k, g k) : f i + f j ≤ g i + g j := by
  let t := (univ : Finset ι).erase i
  have hj : j ∈ t := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
  have heq : ∑ k ∈ t.erase j, f k = ∑ k ∈ t.erase j, g k := by
    apply sum_congr rfl
    intro k hk
    exact h k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1
  have h₁ := sum_erase_add _ f (mem_univ i)
  have h₂ := sum_erase_add _ g (mem_univ i)
  have h₃ := sum_erase_add t f hj
  have h₄ := sum_erase_add t g hj
  dsimp [t] at *
  linarith

/-- Active columns are (a,b) and (-star b,a). -/
def plane (i j : ι) (a b : K) : Matrix ι ι K := fun l k =>
  if k = i then (if l = i then a else 0) + (if l = j then b else 0)
  else if k = j then (if l = i then -star b else 0) + (if l = j then a else 0)
  else (1 : Matrix ι ι K) l k

variable {i j : ι} {a b : K}

lemma plane_col_i (i j : ι) (a b : K) (f : ι → K) :
    ∑ k, f k * plane i j a b k i = f i * a + f j * b := by
  simp [plane, mul_add, sum_add_distrib]

lemma plane_col_j (hij : i ≠ j) (a b : K) (f : ι → K) :
    ∑ k, f k * plane i j a b k j = f i * (-star b) + f j * a := by
  simp [plane, hij.symm, mul_add, sum_add_distrib]

lemma plane_col_k {k : ι} (hki : k ≠ i) (hkj : k ≠ j) (a b : K) (f : ι → K) :
    ∑ l, f l * plane i j a b l k = f k := by
  simp [plane, hki, hkj, Matrix.one_apply]

theorem plane_mem (hij : i ≠ j) (ha : star a = a)
    (hab : a^2 + star b * b = 1) :
    plane i j a b ∈ Matrix.unitaryGroup ι K := by
  change a^2 + (starRingEnd K) b * b = 1 at hab
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext k l
  rw [Matrix.mul_apply]
  by_cases hli : l = i
  · subst l
    rw [plane_col_i]
    by_cases hki : k = i
    · subst k
      simp [plane, hij, hij.symm, ha, ← sq, hab]
    · by_cases hkj : k = j
      · subst k
        simp [plane, hij, hij.symm, ha, Matrix.one_apply]
        ring
      · simp [plane, hij, hij.symm, hki, Ne.symm hki, hkj, Ne.symm hkj, Matrix.one_apply]
  · by_cases hlj : l = j
    · subst l
      rw [plane_col_j hij]
      by_cases hki : k = i
      · subst k
        simp [plane, hij, hij.symm, ha, Matrix.one_apply]
        ring
      · by_cases hkj : k = j
        · subst k
          simp [plane, hij, hij.symm, ha]
          linear_combination hab
        · simp [plane, hij, hij.symm, hki, Ne.symm hki, hkj, Ne.symm hkj, Matrix.one_apply]
    · rw [plane_col_k hli hlj]
      by_cases hki : k = i
      · subst k
        simp [plane, hli, hlj, Ne.symm hli, Matrix.one_apply]
      · by_cases hkj : k = j
        · subst k
          simp [plane, hki, hli, hlj, Ne.symm hlj, Matrix.one_apply]
        · simp [plane, hki, hkj, Matrix.one_apply, eq_comm]

def turn (S U : Matrix ι ι K) : Matrix ι ι K := Uᵀ * S * U

lemma turn_mul (S U V : Matrix ι ι K) : turn S (U*V) = turn (turn S U) V := by
  simp [turn, transpose_mul, Matrix.mul_assoc]

lemma turn_symm {S : Matrix ι ι K} (hs : Sᵀ = S) (U : Matrix ι ι K) :
    (turn S U)ᵀ = turn S U := by simp [turn, transpose_mul, hs, Matrix.mul_assoc]

lemma turn_entry (S U : Matrix ι ι K) (k l : ι) :
    turn S U k l = ∑ t, (∑ s, S s t * U s k) * U t l := by
  simp only [turn, mul_apply, transpose_apply]
  apply sum_congr rfl
  intro t _
  congr 1
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

lemma turn_i (i j : ι) (a b : K) (S : Matrix ι ι K) :
    turn S (plane i j a b) i i =
      S i i*a^2 + (S i j + S j i)*a*b + S j j*b^2 := by
  simp only [turn_entry, plane_col_i]
  ring

lemma turn_j (hij : i ≠ j) (a b : K) (S : Matrix ι ι K) :
    turn S (plane i j a b) j j =
      S j j*a^2 - (S i j + S j i)*a*star b + S i i*(star b)^2 := by
  simp only [turn_entry, plane_col_j hij]
  ring

lemma turn_k {k : ι} (hki : k ≠ i) (hkj : k ≠ j) (a b : K) (S : Matrix ι ι K) :
    turn S (plane i j a b) k k = S k k := by
  simp only [turn_entry, plane_col_k hki hkj]

lemma turn_diagonal (S : Matrix ι ι K) (d : ι → K) (i j : ι) :
    turn S (diagonal d) i j = d i * S i j * d j := by
  simp only [turn, diagonal_transpose, mul_diagonal, diagonal_mul]

lemma turn_diag_diag (d e : ι → K) : turn (diagonal d) (diagonal e) =
    diagonal (fun i => d i * e i ^ 2) := by
  ext i j
  rw [turn_diagonal]
  by_cases h : i = j
  · subst j
    simp; ring
  · simp [h]

lemma unitary_diag (d : ι → ℂ) (hd : ∀ i, ‖d i‖ = 1) :
    diagonal d ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, diagonal_eq_one]
  funext i
  simp [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hd]

lemma sqrt_phase (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ w^2 = z := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z zero_lt_two
  refine ⟨w, ?_, hw⟩
  have h : ‖w‖^2 = 1 := by rw [← norm_pow, hw, hz]
  nlinarith [norm_nonneg w]

end EC2.Wootters
