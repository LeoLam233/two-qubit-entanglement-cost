import EC2.BlockEntropy

/-!
# The full unbalanced block inequality in the manuscript, Eq. (12)

All four masses are arbitrary, and any of them may vanish.  The correction
is written as the Shannon entropy in bits of the four outcomes, less the
binary entropy of their diagonal/off-diagonal class and one bit.
-/
noncomputable section
open scoped BigOperators

namespace EC2
namespace Entropy
variable {r s : Type*} [Fintype r] [Fintype s] [DecidableEq r] [DecidableEq s]

/-- Eq. (10), with no constraints on the relative block weights. -/
theorem four_block_entropy_of_hanner (A B C D : Matrix r s ℂ)
    (hM : gramMass (Matrix.fromBlocks A B C D) = 1)
    (hxy : (gramMass A + gramMass D) + (gramMass B + gramMass C) = 1)
    (hHanner : RectangularHanner (r ⊕ r) (s ⊕ s)) :
    wNats |(gramMass A + gramMass D) - (gramMass B + gramMass C)| +
      (gramEntropy A + gramEntropy B + gramEntropy C + gramEntropy D) -
      Real.binEntropy (gramMass A + gramMass D) - Real.log 2 ≤
      gramEntropy (Matrix.fromBlocks A B C D) := by
  let X : Matrix (r ⊕ r) (s ⊕ s) ℂ := Matrix.fromBlocks A 0 0 D
  let Y : Matrix (r ⊕ r) (s ⊕ s) ℂ := Matrix.fromBlocks 0 B C 0
  have hx : gramMass X = gramMass A + gramMass D :=
    gramSpectrum_sum_fromBlocks_zero A D id
  have hy : gramMass Y = gramMass B + gramMass C :=
    gramSpectrum_sum_fromBlocks_offDiagonal B C id
  have hEX : gramEntropy X = gramEntropy A + gramEntropy D :=
    gramSpectrum_sum_fromBlocks_zero A D Real.negMulLog
  have hEY : gramEntropy Y = gramEntropy B + gramEntropy C :=
    gramSpectrum_sum_fromBlocks_offDiagonal B C Real.negMulLog
  have hmass : gramMass X + gramMass Y = 1 := by rw [hx, hy, hxy]
  have hd := entropy_le_from_hanner
    (gramSpectrum (Matrix.fromBlocks A B C D)) (gramSpectrum X) (gramSpectrum Y)
    (gramSpectrum_nonneg _) (gramSpectrum_nonneg _) (gramSpectrum_nonneg _) hM hmass
    (by
      intro q hq
      have h := hHanner X Y q hq.le
      have hadd : X + Y = Matrix.fromBlocks A B C D := by
        simp [X, Y, Matrix.fromBlocks_add]
      have hsub : X - Y = Matrix.fromBlocks A (-B) (-C) D := by
        ext (i | i) (j | j) <;> simp [X, Y]
      have hneg : rectSchattenNorm (Matrix.fromBlocks A (-B) (-C) D) q =
          rectSchattenNorm (Matrix.fromBlocks A B C D) q := by
        simp only [rectSchattenNorm, gramSpectrum_fromBlocks_neg]
      rw [hadd, hsub, hneg, rectSchattenNorm_rpow _ (by linarith : 0 < q)] at h
      simpa only [← two_mul, rectSchattenNorm] using h)
  change wNats |gramMass X - gramMass Y| + weightedGramEntropy X +
    weightedGramEntropy Y - Real.log 2 ≤ gramEntropy (Matrix.fromBlocks A B C D) at hd
  rw [← hx, ← hy, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    show 1 - gramMass X = gramMass Y by linarith]
  linarith [gramEntropy_decomposition X, gramEntropy_decomposition Y]

end Entropy

variable {r s : Type*} [Fintype r] [Fintype s] [DecidableEq r] [DecidableEq s]

theorem sum_matrixBlock_weights (M : Matrix (Q × r) (Q × s) ℂ) :
    (∑ i : Q, ∑ j : Q, matrixWeight (matrixBlock M i j)) = matrixWeight M := by
  simp only [matrixWeight, matrixBlock, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

def fourOutcomeBits (M : Matrix (Q × r) (Q × s) ℂ) : ℝ :=
  (∑ i : Q, ∑ j : Q, Real.negMulLog (matrixWeight (matrixBlock M i j))) / Real.log 2

def diagonalMass (M : Matrix (Q × r) (Q × s) ℂ) : ℝ :=
  matrixWeight (matrixBlock M 0 0) + matrixWeight (matrixBlock M 1 1)

def offDiagonalMass (M : Matrix (Q × r) (Q × s) ℂ) : ℝ :=
  matrixWeight (matrixBlock M 0 1) + matrixWeight (matrixBlock M 1 0)

/-- The unbalanced generalization of Eq. (5) in bits. -/
theorem general_block_entropy_of_hanner
    (M : Matrix (Q × r) (Q × s) ℂ) (hM : matrixWeight M = 1)
    (hHanner : Entropy.RectangularHanner (r ⊕ r) (s ⊕ s)) :
    Entropy.wBits |diagonalMass M - offDiagonalMass M| +
      (∑ i : Q, ∑ j : Q, weightedBlockEntropy (matrixBlock M i j)) +
      fourOutcomeBits M - Real.binEntropy (diagonalMass M) / Real.log 2 - 1 ≤
        entropyBits (gramState M hM) := by
  let A := matrixBlock M 0 0
  let B := matrixBlock M 0 1
  let C := matrixBlock M 1 0
  let D := matrixBlock M 1 1
  have hm : Entropy.gramMass (Matrix.fromBlocks A B C D) = 1 := by
    have hr := Entropy.gramMass_reindex (Entropy.qubitSumEquiv r) (Entropy.qubitSumEquiv s) M
    rw [Entropy.reindex_qubitSum, gramMass_eq_matrixWeight M, hM] at hr
    exact hr
  have hxy : (Entropy.gramMass A + Entropy.gramMass D) +
      (Entropy.gramMass B + Entropy.gramMass C) = 1 := by
    simp only [gramMass_eq_matrixWeight, A, B, C, D]
    have ht := (sum_matrixBlock_weights M).trans hM
    simp only [Fin.sum_univ_two] at ht
    linarith
  have h := Entropy.four_block_entropy_of_hanner A B C D hm hxy hHanner
  have he : Entropy.gramEntropy (Matrix.fromBlocks A B C D) = Entropy.gramEntropy M := by
    have hr := Entropy.gramEntropy_reindex (Entropy.qubitSumEquiv r) (Entropy.qubitSumEquiv s) M
    rw [Entropy.reindex_qubitSum] at hr
    exact hr
  rw [he] at h
  simp only [gramMass_eq_matrixWeight, A, B, C, D] at h
  rw [gramState_entropy]
  simp only [fourOutcomeBits, diagonalMass, offDiagonalMass, Entropy.wBits,
    Fin.sum_univ_two, weightedBlockEntropy_eq_spectral]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  field_simp
  linarith

end EC2
