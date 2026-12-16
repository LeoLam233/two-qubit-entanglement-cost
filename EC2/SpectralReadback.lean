import EC2.Semantics
import EC2.RealRoot
import EC2.OperationalLimits

/-! Nonparametric spectral readback and uniqueness with multiplicities. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped Matrix ComplexConjugate
namespace EC2.Closed

/-- The list is computed from the actual characteristic polynomial,
including all algebraic multiplicities. -/
def orderedRoots (ρ : MState (Q × Q)) : List ℝ :=
  (((twoQubitMatrix ρ * physicalFlip ρ).charpoly.roots).map
    (fun z : ℂ => Real.sqrt z.re)).sort (· ≥ ·)

theorem orderedRoots_eq (ρ : MState (Q × Q))
    (d : Fin 4 → ℝ) (hd : ∀ i, 0 ≤ d i) (ho : Antitone d)
    (hp : (twoQubitMatrix ρ * physicalFlip ρ).charpoly =
        ∏ i, (Polynomial.X - Polynomial.C ((d i:ℂ)^2))) :
    orderedRoots ρ = List.ofFn d := by
  have he : (twoQubitMatrix ρ * physicalFlip ρ).charpoly.roots =
      Multiset.map (fun i => (d i:ℂ)^2) Finset.univ.val := by
    rw [hp,Polynomial.roots_prod]
    · simp_rw [Polynomial.roots_X_sub_C]
      rw [Multiset.bind_singleton]
    · exact Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.X_sub_C_ne_zero _)
  have hs : (fun i => Real.sqrt (((d i:ℂ)^2).re)) = d := by
    funext i
    rw [← Complex.ofReal_pow, Complex.ofReal_re, Real.sqrt_sq (hd i)]
  simp_rw [orderedRoots,he,Fin.univ_val_map,Multiset.map_coe,List.map_ofFn,Function.comp_def,
    hs, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact ho.sortedGE_ofFn

theorem roots_unique (ρ : MState (Q × Q)) :
    ∃! d : Fin 4 → ℝ, (∀ i, 0 ≤ d i) ∧ Antitone d ∧
      (twoQubitMatrix ρ * physicalFlip ρ).charpoly =
        ∏ i, (Polynomial.X - Polynomial.C ((d i:ℂ)^2)) := by
  obtain ⟨d,hd,ho,hp,_,_⟩ := ordered_wootters ρ
  refine ⟨d,⟨hd,ho,hp⟩,?_⟩
  rintro e ⟨he,hf,hg⟩
  rw [← List.ofFn_inj,← orderedRoots_eq ρ e he hf hg,← orderedRoots_eq ρ d hd ho hp]

/-- Equivalent formulation of the concurrence and operational formulas
whose right hand sides are read off directly from the spin-flip spectrum. -/
theorem spectral_readback (ρ : MState (Q × Q)) :
    ∃ a b c d : ℝ, orderedRoots ρ = [a,b,c,d] ∧
      0 ≤ d ∧ d ≤ c ∧ c ≤ b ∧ b ≤ a ∧
      concurrence ρ = max 0 (a-b-c-d) ∧
      formationBits ρ = Entropy.wBits (max 0 (a-b-c-d)) ∧
      IsLeast {R : ℝ | Operational.AchievableDilutionRate ρ R}
        (Entropy.wBits (max 0 (a-b-c-d))) ∧
      Operational.entanglementCost ρ =
        ENNReal.ofReal (Entropy.wBits (max 0 (a-b-c-d))) := by
  obtain ⟨d,hd,ho,hp,hc,hf⟩ := ordered_wootters ρ
  refine ⟨d 0,d 1,d 2,d 3,?_,hd 3,ho (by decide),ho (by decide),ho (by decide),hc,hf,?_,?_⟩
  · rw [orderedRoots_eq ρ d hd ho hp]
    rfl
  · rw [← hc]
    exact Operational.optimal_rate ρ
  · rw [← hc,entanglement_cost_formula]


open ConcurrenceReduction Wootters
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- For real inputs the Hermitian operator in (22) is real symmetric. -/
theorem signedSpin_real_symmetric (ρ : MState (Q × Q))
    (hr : ∀ i j, (twoQubitMatrix ρ i j).im = 0) :
    (signedSpin ρ).matᵀ = (signedSpin ρ).mat ∧
      ∀ i j, ((signedSpin ρ).mat i j).im = 0 := by
  let H := qubitHermitian ρ
  have he : H.matᵀ = H.mat := by
    ext i j
    have hh := congrArg (fun M => M i j) H.H.eq
    change conj (twoQubitMatrix ρ j i) = twoQubitMatrix ρ i j at hh
    change twoQubitMatrix ρ j i = twoQubitMatrix ρ i j
    rw [← hh,(Complex.conj_eq_iff_im.mpr (hr j i))]
  have hp := HermitianMat.zero_le_iff.mp H.sqrt_nonneg
  have hs : H.sqrt.matᵀ = H.sqrt.mat := by
    have hd : H.sqrt.matᵀ * H.sqrt.matᵀ = H.mat := by
      rw [← transpose_mul, H.sqrt_sq (H_nonneg ρ),he]
    exact (CFC.sqrt_unique hd hp.transpose.nonneg).symm.trans
      (CFC.sqrt_unique (H.sqrt_sq (H_nonneg ρ)) hp.nonneg)
  have ht : (signedSpin ρ).matᵀ = (signedSpin ρ).mat := by
    rw [signedSpin_mat, transpose_mul,transpose_mul,J_transpose]
    change H.sqrt.matᵀ * (_ * H.sqrt.matᵀ) = H.sqrt.mat * _ * H.sqrt.mat
    rw [hs, Matrix.mul_assoc]
  refine ⟨ht, ?_⟩
  intro i j
  have hz := congrArg (fun M => M j i) (signedSpin ρ).H.eq
  change conj ((signedSpin ρ).mat i j) = (signedSpin ρ).mat j i at hz
  exact Complex.conj_eq_iff_im.mp (hz.trans (congrArg (fun M => M i j) ht))

end EC2.Closed
