import EC2.ClosedCore

/-! Standalone, unconditional versions of the intermediate entropy formulas
in the proof of Lemma 1. Gram entropies are in natural units here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix Set
namespace EC2.Closed
open Entropy

variable {r s : Type} [Fintype r] [Fintype s] [DecidableEq r] [DecidableEq s]

/-- Equation (6), with the norm and exponent quantifiers visible. -/
theorem hanner (X Y : Matrix r s ℂ) (q : ℝ) (hq : 2 ≤ q) :
    rectSchattenNorm (X + Y) q ^ q + rectSchattenNorm (X - Y) q ^ q ≤
      (rectSchattenNorm X q + rectSchattenNorm Y q) ^ q +
        |rectSchattenNorm X q - rectSchattenNorm Y q| ^ q :=
  complex_rectangular_hanner _ _ X Y q hq

theorem padding (t u : Type) [Fintype t] [Fintype u] [DecidableEq t] [DecidableEq u]
    (Z : Matrix r s ℂ) (q : ℝ) (hq : 0 < q) :
    rectSchattenNorm (fromBlocks Z 0 0 (0 : Matrix t u ℂ)) q = rectSchattenNorm Z q := by
  have hz : gramSpectrum (0 : Matrix t u ℂ) = 0 := by
    apply eq_zero_of_nonneg_mass_zero _ (gramSpectrum_nonneg _)
    exact (gramMass_eq_matrixWeight _).trans matrixWeight_zero
  have h := gramSpectrum_sum_fromBlocks_zero Z (0 : Matrix t u ℂ) (fun x => x ^ (q/2))
  simp only [hz,Pi.zero_apply,Real.zero_rpow (by positivity : q/2 ≠ 0),
    Finset.sum_const_zero,add_zero] at h
  exact congrArg (fun a : ℝ => a ^ (1/q)) h

abbrev diagPart (A D : Matrix r s ℂ) := fromBlocks A 0 0 D
abbrev offPart (B C : Matrix r s ℂ) := fromBlocks (0 : Matrix r s ℂ) B C 0

/-- Equation (7), valid also at q=2. -/
theorem block_hanner (A B C D : Matrix r s ℂ) (q : ℝ) (hq : 2 ≤ q) :
    2 * rectSchattenNorm (fromBlocks A B C D) q ^ q ≤
      (rectSchattenNorm (diagPart A D) q + rectSchattenNorm (offPart B C) q) ^ q +
      |rectSchattenNorm (diagPart A D) q - rectSchattenNorm (offPart B C) q| ^ q := by
  have h := hanner (diagPart A D) (offPart B C) q hq
  have ha : diagPart A D + offPart B C = fromBlocks A B C D := by
    simp [diagPart,offPart,fromBlocks_add]
  have hs : diagPart A D - offPart B C = fromBlocks A (-B) (-C) D := by
    ext (i|i) (j|j) <;> simp [diagPart,offPart]
  rw [ha,hs] at h
  simpa only [rectSchattenNorm, gramSpectrum_fromBlocks_neg, ← two_mul] using h

/-- Equation (8) for the actual logarithm of the norm. -/
theorem log_norm_derivative (Z : Matrix r s ℂ) (hz : matrixWeight Z ≠ 0) :
    HasDerivAt (fun q : ℝ => Real.log (rectSchattenNorm Z q))
      (-Sᵥₙ (MState.pure (Ket.normalize (fun ab : r × s => Z ab.1 ab.2)
         (matrixWeight_ne_zero_exists Z hz))).traceRight / 4) 2 := by
  rw [normalized_block_entropy Z hz]
  have hp : spectralNorm (gramSpectrum Z) 2 ≠ 0 := by
    rw [spectralNorm_two]
    apply (Real.sqrt_pos.mpr _).ne'
    change 0 < gramMass Z
    rw [gramMass_eq_matrixWeight]
    exact lt_of_le_of_ne (matrixWeight_nonneg Z) (Ne.symm hz)
  have h := (hasDerivAt_spectralNorm_two _ (gramSpectrum_nonneg Z)).log hp
  convert h using 1 <;> try rfl
  field_simp

/-- Equation (9), including coincident norms and zero matrices. -/
theorem block_derivative (X Y : Matrix r s ℂ) (hxy : gramMass X + gramMass Y = 1) :
    HasDerivWithinAt (fun q : ℝ => (rectSchattenNorm X q + rectSchattenNorm Y q) ^ q +
      |rectSchattenNorm X q - rectSchattenNorm Y q| ^ q)
      (Real.log 2 - wNats |gramMass X - gramMass Y| -
        weightedGramEntropy X - weightedGramEntropy Y) (Ioi 2) 2 :=
  hasDerivWithinAt_hanner_entropy_rhs
    (hasDerivAt_spectralNorm_two _ (gramSpectrum_nonneg X))
    (hasDerivAt_spectralNorm_two _ (gramSpectrum_nonneg Y))
    (by rw [rectSchattenNorm,spectralNorm_two];positivity) (by rw [rectSchattenNorm,spectralNorm_two];positivity)
    (spectralNorm_two_sq (gramSpectrum_nonneg X)) (spectralNorm_two_sq (gramSpectrum_nonneg Y)) hxy

/-- Equation (10). -/
theorem split_entropy (A B C D : Matrix r s ℂ)
    (hm : gramMass (fromBlocks A B C D) = 1)
    (hxy : gramMass (diagPart A D) + gramMass (offPart B C) = 1) :
    wNats |gramMass (diagPart A D) - gramMass (offPart B C)| +
      weightedGramEntropy (diagPart A D) + weightedGramEntropy (offPart B C) - Real.log 2 ≤
      gramEntropy (fromBlocks A B C D) := by
  apply entropy_le_from_hanner _ _ _ (gramSpectrum_nonneg _)
    (gramSpectrum_nonneg _) (gramSpectrum_nonneg _) hm hxy
  intro q hq
  have h := block_hanner A B C D q hq.le
  rw [rectSchattenNorm_rpow _ (by linarith : 0 < q)] at h
  exact h

/-- Equation (11), including vanishing masses. -/
theorem split_balance (A B C D : Matrix r s ℂ) (x y : ℝ)
    (hA : gramMass A = x/2) (hB : gramMass B = y/2)
    (hC : gramMass C = y/2) (hD : gramMass D = x/2) (hxy : x+y = 1) :
    weightedGramEntropy (diagPart A D) + weightedGramEntropy (offPart B C) =
    Real.log 2 + weightedGramEntropy A + weightedGramEntropy B +
      weightedGramEntropy C + weightedGramEntropy D := by
  have hx : gramMass (diagPart A D) = gramMass A + gramMass D :=
    gramSpectrum_sum_fromBlocks_zero A D id
  have hy : gramMass (offPart B C) = gramMass B + gramMass C :=
    gramSpectrum_sum_fromBlocks_offDiagonal B C id
  have he : gramEntropy (diagPart A D) = gramEntropy A + gramEntropy D :=
    gramSpectrum_sum_fromBlocks_zero A D Real.negMulLog
  have hf : gramEntropy (offPart B C) = gramEntropy B + gramEntropy C :=
    gramSpectrum_sum_fromBlocks_offDiagonal B C Real.negMulLog
  rw [gramEntropy_decomposition,gramEntropy_decomposition A,gramEntropy_decomposition D,
    hx,hA,hD,show x/2+x/2=x by ring] at he
  rw [gramEntropy_decomposition,gramEntropy_decomposition B,gramEntropy_decomposition C,
    hy,hB,hC,show y/2+y/2=y by ring] at hf
  have hc := balanced_classical_entropy x y hxy
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, show 1-x=y by linarith] at hc
  linarith

/-- At either zero-mass endpoint the bound in Lemma 1 is an identity. -/
theorem balanced_endpoint (M : Matrix (Q × r) (Q × s) ℂ) (x y : ℝ)
    (hM : matrixWeight M = 1)
    (h00 : matrixWeight (matrixBlock M 0 0) = x/2)
    (h01 : matrixWeight (matrixBlock M 0 1) = y/2)
    (h10 : matrixWeight (matrixBlock M 1 0) = y/2)
    (h11 : matrixWeight (matrixBlock M 1 1) = x/2)
    (hxy : x+y = 1) (hz : x = 0 ∨ y = 0) :
    wBits |x-y| + (∑ i : Q, ∑ j : Q, weightedBlockEntropy (matrixBlock M i j)) =
      EC2.entropyBits (gramState M hM) := by
  let A := matrixBlock M 0 0
  let B := matrixBlock M 0 1
  let C := matrixBlock M 1 0
  let D := matrixBlock M 1 1
  have hm : gramEntropy M = gramEntropy (fromBlocks A B C D) := by
    have h := gramEntropy_reindex (qubitSumEquiv r) (qubitSumEquiv s) M
    rw [reindex_qubitSum] at h
    exact h.symm
  have hz0 : gramEntropy (0 : Matrix r s ℂ) = 0 := by
    have hp : gramSpectrum (0 : Matrix r s ℂ) = 0 := by
      apply eq_zero_of_nonneg_mass_zero _ (gramSpectrum_nonneg _)
      exact (gramMass_eq_matrixWeight _).trans matrixWeight_zero
    simp [gramEntropy,hp,Entropy.entropy]
  have he : gramEntropy M = gramEntropy A + gramEntropy B + gramEntropy C + gramEntropy D := by
    rw [hm]
    rcases hz with h|h
    · have ha : A = 0 := (matrixWeight_eq_zero _).mp (h00.trans (by rw [h,zero_div]))
      have hd : D = 0 := (matrixWeight_eq_zero _).mp (h11.trans (by rw [h,zero_div]))
      rw [ha,hd,hz0,zero_add,add_zero]
      exact gramSpectrum_sum_fromBlocks_offDiagonal B C Real.negMulLog
    · have hb : B = 0 := (matrixWeight_eq_zero _).mp (h01.trans (by rw [h,zero_div]))
      have hc : C = 0 := (matrixWeight_eq_zero _).mp (h10.trans (by rw [h,zero_div]))
      rw [hb,hc,hz0,add_zero,add_zero]
      exact gramSpectrum_sum_fromBlocks_zero A D Real.negMulLog
  have hc := balanced_classical_entropy x y hxy
  have hx : Real.binEntropy x = 0 := by
    rcases hz with h|h
    · simp [h]
    · simp [show x=1 by linarith]
  have h1 : |x-y| = 1 := by
    rcases hz with h|h
    · rw [h,show y=1 by linarith];norm_num
    · rw [h,show x=1 by linarith];norm_num
  rw [hx,zero_add] at hc
  rw [h1,wBits_one,gramState_entropy]
  simp only [Fin.sum_univ_two,weightedBlockEntropy_eq_spectral,h00,h01,h10,h11]
  unfold A B C D at he
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  field_simp
  linarith

end EC2.Closed
