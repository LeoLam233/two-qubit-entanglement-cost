import EC2.APrepare
import EC2.BasisTransport

/-!
The rank criterion in both directions. For preparation, the only resource
restriction is the actual Schmidt dimension. Zero singular values pad the
right singular basis to exactly the number of input Schmidt labels.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Matrix
open Matrix
namespace EC2.Operational

set_option maxHeartbeats 650000 in
theorem factor_rank {a D : ℕ} (Z : Matrix (Fin a) (Fin a) ℂ)
    (hD : D ≤ a) (h : Z.rank ≤ D) :
    ∃ A B : Matrix (Fin a) (Fin D) ℂ, Bᴴ * B = 1 ∧ Z = A * Bᵀ := by
  classical
  let H : (Zᴴ * Z).IsHermitian := (posSemidef_conjTranspose_mul_self Z).1
  let s := Finset.univ.filter fun i => H.eigenvalues i ≠ 0
  have hs : s.card ≤ D := by
    unfold s
    rw [← Fintype.card_subtype, ← H.rank_eq_card_non_zero_eigs,
      Matrix.rank_conjTranspose_mul_self]
    exact h
  obtain ⟨u,hsu,_,hu⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s) hs
    (by simpa using hD)
  let e : Fin D ≃ ↥u := (Fintype.equivFinOfCardEq (by simpa using hu)).symm
  let f : Fin D → Fin a := fun k => (e k).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  obtain ⟨V,W,hvw⟩ := Matrix.exists_svd_sqrt_eigenvalues Z
  let t : Fin a → ℂ := fun i => (Real.sqrt (H.eigenvalues i) : ℂ)
  let A : Matrix (Fin a) (Fin D) ℂ := fun i k => V.val i (f k) * t (f k)
  let B : Matrix (Fin a) (Fin D) ℂ := fun i k => conj (W.val i (f k))
  refine ⟨A,B,?_,?_⟩
  · have hW : W.valᴴ * W.val = 1 := W.2.1
    ext i j
    have hw := congrArg (fun M : Matrix (Fin a) (Fin a) ℂ => M (f j) (f i)) hW
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Matrix.one_apply, hf.eq_iff] at hw
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, B,
      starRingEnd_self_apply, Matrix.one_apply]
    simpa only [mul_comm, eq_comm] using hw
  · change Z = V.val * Matrix.diagonal t * W.valᴴ at hvw
    ext i j
    rw [hvw]
    conv_lhs => rw [Matrix.mul_apply]
    conv_rhs => rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def,
      Matrix.transpose_apply, A,B]
    let g : Fin a → ℂ := fun k => V.val i k * t k * conj (W.val j k)
    calc
      ∑ k, g k = ∑ k ∈ u, g k := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro k _ hku
        have hz : H.eigenvalues k = 0 := by
          by_contra hn
          exact hku (hsu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
        simp [g,t,hz]
      _ = ∑ k : ↥u, g k.val := (Finset.sum_attach u g).symm
      _ = _ := (e.sum_comp (fun k => g k.val)).symm

theorem prepare_rank {a k : ℕ} [NeZero a] (Y : MState (Fin a × Fin a))
    (hD : 2 ^ k ≤ a) (h : RankDecomp (2 ^ k) Y.m) :
    FiniteLOCC (bellPairs k).m Y.m := by
  obtain ⟨ι,fi,Z,hZ,hY⟩ := h
  choose A B hb he using fun i => factor_rank (Z i) hD (hZ i)
  have hA : ∑ i, matrixWeight (A i) = 1 := by
    rw [← outer_mass Y Z hY]
    exact Finset.sum_congr rfl fun i _ => (isometry_weight _ _ (hb i)).symm.trans
      (congrArg matrixWeight (he i).symm)
  rw [bell_outer, hY]
  simp_rw [he]
  exact prepare_factored _ _ hb hA

theorem ensemble_rank {a b ι : Type} [Fintype a] [Fintype b] [Fintype ι]
    [DecidableEq a] [DecidableEq b] [Nonempty a] [Nonempty b]
    {D : ℕ} (e : PEnsemble (a × b) ι)
    (hr : ∀ i, (coefficientMatrix (e.states i)).rank ≤ D) :
    RankDecomp D (Ensemble.mix (Ensemble.toMEnsemble e)).m := by
  rw [Ensemble.mix_of]
  apply RankDecomp.sum
  intro i
  let c : ℂ := Real.sqrt (e.distr i : ℝ)
  let Z := coefficientMatrix (e.states i)
  have hp : c * conj c = ((e.distr i : ℝ) : ℂ) := by
    simp only [c, Complex.conj_ofReal, ← pow_two]
    exact_mod_cast Real.sq_sqrt (e.distr i).zero_le_coe
  have he : (e.distr i : ℝ) • (MState.pure (e.states i)).m = outer (c • Z) := by
    rw [outer_scale, hp]
    ext x y
    simp [outer, MState.m, MState.pure, Matrix.vecMulVec_apply, Bra.eq_conj,
      Complex.real_smul, Z, coefficientMatrix]
  rw [show ((Ensemble.toMEnsemble e).distr i : ℝ) •
      ((Ensemble.toMEnsemble e).states i).m = _ from he]
  apply RankDecomp.single
  by_cases h : c = 0
  · simp [h]
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero h)]
  exact hr i

end EC2.Operational
