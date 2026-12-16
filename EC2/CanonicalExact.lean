import EC2.ClosedCore

/-! Two additional exact identities used in the prose proof of Lemma 2.
The main inequality itself uses the simpler column-ensemble upper bound.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped Matrix ComplexConjugate
namespace EC2.Closed
open Wootters ConcurrenceAlgebra ConcurrenceBloch ConcurrenceReduction

/-- The difference of the two ordered singular values in (15). -/
lemma gap_two {a b : ℝ} (ha : 0 ≤ a) (d : Fin 2 → ℝ) (hd : ∀ i, 0 ≤ d i)
    (ho : Antitone d)
    (h : let D := diagonal (fun i => (d i : ℂ))
         let X : Matrix (Fin 2) (Fin 2) ℂ := !![-a,-b;-b,0]
         (Dᴴ * D).charpoly = (Xᴴ * X).charpoly) :
    d 0 - d 1 = a := by
  let D := diagonal (fun i => (d i : ℂ))
  let X : Matrix (Fin 2) (Fin 2) ℂ := !![-a,-b;-b,0]
  change (Dᴴ * D).charpoly = (Xᴴ * X).charpoly at h
  have htr : (Dᴴ * D).trace = (Xᴴ * X).trace := by
    rw [trace_eq_neg_charpoly_coeff,trace_eq_neg_charpoly_coeff,h]
  have hdet : (Dᴴ * D).det = (Xᴴ * X).det := by
    rw [det_eq_sign_charpoly_coeff,det_eq_sign_charpoly_coeff,h]
  rw [det_mul,det_mul] at hdet
  have ht := congrArg Complex.re htr
  have he := congrArg Complex.re hdet
  simp [D,X,trace,diag,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im,
    Matrix.det_fin_two] at ht he
  have hp : d 0 * d 1 = b^2 := by
    apply (sq_eq_sq₀ (mul_nonneg (hd 0) (hd 1)) (sq_nonneg _)).mp
    nlinarith only [he]
  apply (sq_eq_sq₀ (sub_nonneg.mpr (ho (by decide : (0:Fin 2) ≤ 1))) ha).mp
  nlinarith only [hp,ht]

/-- Normalization explicitly included: if ρ = ZZ†/N with Z as in (14),
then C(ρ) = 2 L t / N. Allows s,r to be any reals. -/
theorem canonical_concurrence (ρ : MState (Q × Q)) (L u v s t r : ℝ)
    (hL : 0 ≤ L) (ht : 0 ≤ t)
    (hN : 0 < canonicalMass L u v s t r)
    (hρ : twoQubitMatrix ρ =
      (canonicalMass L u v s t r)⁻¹ • canonicalDensity L u v s t r) :
    concurrence ρ = 2 * L * t / canonicalMass L u v s t r := by
  let N := canonicalMass L u v s t r
  let c := 2 * L * t / N
  let b := L * r / N
  let α := Real.sqrt N⁻¹
  let Z := canonicalFactor L ((u:ℂ) + Complex.I * (v:ℂ)) s t r
  let A := (α:ℂ) • Z
  have hs : (α:ℂ) * α = (N:ℂ)⁻¹ := by
    have he : α * α = N⁻¹ := by rw [← pow_two];exact Real.sq_sqrt (inv_nonneg.mpr hN.le)
    exact_mod_cast he
  have hg : A * Aᴴ = (qubitHermitian ρ).mat := by
    rw [show (qubitHermitian ρ).mat = twoQubitMatrix ρ from rfl,hρ]
    simp only [A,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,hs]
    change ((N:ℂ)⁻¹) • (Z * Zᴴ) = (N⁻¹:ℝ) • (Z * Zᴴ)
    ext i j
    simp [Complex.real_smul]
  have hp : pair A = !![-(c:ℂ),-(b:ℂ);-(b:ℂ),0] := by
    simp only [pair,A,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hs,
      Z,canonical_spin_flip]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [b,c,div_eq_mul_inv] <;> ring
  obtain ⟨U,hu,d,hd,ho,he⟩ := takagi (pair A) (pair_symm A)
  have hc : 0 ≤ c := div_nonneg (by positivity) hN.le
  have hx : d 0 - d 1 = c := by
    apply gap_two (b := b) hc d hd ho
    have h := charpoly_turn (pair A) U hu
    rw [he,hp] at h
    exact h
  rw [wootters_spectral, formula_of_factor _ (H_nonneg ρ) A hg U hu d hd ho he, Fin.sum_univ_two,
    show 2*d 0 - (d 0 + d 1) = c by linarith, max_eq_right hc]

/-- Equation (20) in the computational frame, without the phase gauge or
any marginal condition. The axes can be transported by local unitaries. -/
theorem transverse_z_exact (ρ : MState (Q × Q)) :
    transverseBound ρ Pauli.zAxis Pauli.zAxis =
      2 * (‖ρ.m (0,0) (1,1)‖ + ‖ρ.m (0,1) (1,0)‖) := by
  obtain ⟨α,β,_,_,hw,hz⟩ := exists_nonnegative_antidiagonal_gauge ρ
  let σ := localConj ρ (phaseUnitary α) (phaseUnitary β)
  change σ.m (0,0) (1,1) = (‖ρ.m (0,0) (1,1)‖ : ℂ) at hw
  change σ.m (0,1) (1,0) = (‖ρ.m (0,1) (1,0)‖ : ℂ) at hz
  rw [← transverseBound_localConj_phase ρ β α,transverseBound_zAxis_gauge σ
    (by rw [hw];rfl) (by rw [hz];rfl) (by rw [hw];exact norm_nonneg _)
      (by rw [hz];exact norm_nonneg _),hw,hz]
  rfl

end EC2.Closed
