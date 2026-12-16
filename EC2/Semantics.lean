import EC2.Closed
import EC2.FFuchs
import EC2.ConsequencesLOCCSoundness

/-!
Concrete readback lemmas for the physical definitions. These allow auditing the
scope of the statements without depending on the interpretation of API names.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped Matrix Kronecker ComplexOrder ComplexConjugate
namespace EC2.Closed

variable {d a b : Type} [Fintype d] [Fintype a] [Fintype b]
  [DecidableEq d] [DecidableEq a] [DecidableEq b]

/-- Exactly the positive semidefinite matrices of unit trace, not merely a subclass. -/
theorem density_iff (X : Matrix d d ℂ) :
    (∃ ρ : MState d, ρ.m = X) ↔ X.PosSemidef ∧ X.trace = 1 := by
  constructor
  · rintro ⟨ρ,rfl⟩;exact ⟨ρ.psd,ρ.tr'⟩
  · rintro ⟨h,t⟩
    let H : HermitianMat d ℂ := ⟨X,h.isHermitian⟩
    refine ⟨⟨H,HermitianMat.zero_le_iff.mpr h,?_⟩,rfl⟩
    rw [HermitianMat.trace_eq_re_trace]
    change X.trace.re = 1
    rw [t];rfl

theorem von_neumann_bits (ρ : MState d) :
    entropyBits ρ = (∑ i, Real.negMulLog (ρ.M.H.eigenvalues i)) / Real.log 2 := rfl

/-- E_F as a real infimum over arbitrary finite label types. No optimality assumed. -/
theorem formation_inf [Nonempty a] [Nonempty b] (ρ : MState (a × b)) :
    IsGLB {r : ℝ | ∃ (ι : Type) (_ : Fintype ι) (e : PEnsemble (a × b) ι),
      Ensemble.mix (Ensemble.toMEnsemble e) = ρ ∧
      r = ∑ i, (e.distr i : ℝ) * entropyBits (MState.pure (e.states i)).traceRight}
      (formationBits ρ) := by
  constructor
  · rintro _ ⟨ι,f,e,rfl,rfl⟩
    exact formationBits_le_pure_average e
  · intro r hr
    by_contra! h
    obtain ⟨m,_,e,he,ht⟩ := exists_pure_ensemble_formationBits_lt ρ (sub_pos.mpr h)
    have hl := hr (show _ ∈ {r : ℝ | ∃ (ι : Type) (_ : Fintype ι)
      (e : PEnsemble (a × b) ι), Ensemble.mix (Ensemble.toMEnsemble e) = ρ ∧
      r = ∑ i, (e.distr i : ℝ) * entropyBits (MState.pure (e.states i)).traceRight} from
      ⟨Fin m,inferInstance,e,he,rfl⟩)
    linarith

theorem physical_AB (Ω : MState ((Q × a) × (Q × b))) (i j : Q × Q) :
    (marginalAB Ω).m i j =
      ∑ p : a × b, Ω.m ((i.1,p.1),(i.2,p.2)) ((j.1,p.1),(j.2,p.2)) := rfl

theorem physical_aux (Ω : MState ((Q × a) × (Q × b))) (i j : a × b) :
    (marginalAux Ω).m i j =
      ∑ p : Q × Q, Ω.m ((p.1,i.1),(p.2,i.2)) ((p.1,j.1),(p.2,j.2)) := rfl

theorem physical_product (ρ : MState (Q × Q)) (σ : MState (a × b))
    (i j : (Q × a) × (Q × b)) :
    (partnerProduct ρ σ).m i j =
      ρ.m (i.1.1,i.2.1) (j.1.1,j.2.1) * σ.m (i.1.2,i.2.2) (j.1.2,j.2.2) := rfl

theorem pauli_y_pair :
    ConcurrenceAlgebra.spinFlipJ =
      let Y := Pauli.observable ![0,1,0]
      (Y ⊗ₖ Y).submatrix twoQubitIndex twoQubitIndex := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ConcurrenceAlgebra.spinFlipJ,Pauli.observable,
    twoQubitIndex,kroneckerMap_apply,Complex.I_mul_I]

theorem transverse_max (ρ : MState (Q × Q)) (n m : ConcurrenceGeometry.Vec3) :
    IsGreatest (transverseValues ρ n m) (transverseBound ρ n m) :=
  ⟨transverseBound_attained ρ n m, fun _ h => le_csSup (transverseValues_bddAbove ρ n m) h⟩

/-- Strict increase even with the two endpoints included. -/
theorem wBits_strict : StrictMonoOn Entropy.wBits (Set.Icc 0 1) := by
  intro x hx y hy h
  have hb (z : ℝ) : (1 + Real.sqrt (1-z^2))/2 ∈ Set.Icc (2⁻¹ : ℝ) 1 := by
    have hz := Real.sqrt_nonneg (1-z^2)
    have hl : Real.sqrt (1-z^2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg z])
    constructor <;> linarith
  apply div_lt_div_of_pos_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2))
  apply Real.binEntropy_strictAntiOn (hb y) (hb x)
  have hs : Real.sqrt (1-y^2) < Real.sqrt (1-x^2) :=
    Real.sqrt_lt_sqrt (by nlinarith [hy.1,hy.2]) (by nlinarith [hx.1])
  linarith

/-- Cancellation of the final correction in (12), including x=0 and y=0. -/
theorem balanced_cancellation (M : Matrix (Q × a) (Q × b) ℂ) (x y : ℝ)
    (h00 : matrixWeight (matrixBlock M 0 0) = x / 2)
    (h01 : matrixWeight (matrixBlock M 0 1) = y / 2)
    (h10 : matrixWeight (matrixBlock M 1 0) = y / 2)
    (h11 : matrixWeight (matrixBlock M 1 1) = x / 2)
    (hxy : x+y = 1) :
    fourOutcomeBits M - Real.binEntropy (diagonalMass M) / Real.log 2 - 1 = 0 := by
  simp only [fourOutcomeBits,diagonalMass,Fin.sum_univ_two,h00,h01,h10,h11,
    show x/2 + x/2 = x by ring]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  field_simp
  linarith [Entropy.balanced_classical_entropy x y hxy]

end EC2.Closed
