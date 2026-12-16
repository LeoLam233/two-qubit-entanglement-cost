import EC2.FBures
import EC2.WPlane

/-!
The other dimension-free bound. In an eigenbasis of P−Q test against
the diagonal sign. This gives the square-root trace inequality without
requiring strictly positive inputs or a limiting argument.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder
namespace EC2.Error
variable {d : Type} [Fintype d] [DecidableEq d]

lemma positive_diff_diagonal {P Q : Matrix d d ℂ} (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (x : d → ℝ) (he : P-Q = diagonal (fun i => (x i:ℂ))) :
    ((P-Q)*(P-Q)).trace.re ≤ (P*P-Q*Q).traceNorm := by
  let s (i : d) := if 0 ≤ x i then (1:ℂ) else -1
  let S : unitaryGroup d ℂ :=
    ⟨diagonal s,Wootters.unitary_diag _ (fun i => by unfold s;split <;> simp)⟩
  refine le_trans ?_ ((dual_unitary _).2 ⟨S,rfl⟩)
  have hd : P*P-Q*Q = P*(P-Q) + (P-Q)*Q := by rw [Matrix.mul_sub,Matrix.sub_mul];abel
  rw [hd,he]
  simp only [S,Matrix.trace,Matrix.diag,Complex.re_sum,Matrix.diagonal_mul,Matrix.add_apply,
    Matrix.mul_diagonal]
  apply Finset.sum_le_sum
  intro i _
  have ha : 0 ≤ (P i i).re := (Complex.nonneg_iff.mp hp.diag_nonneg).1
  have hb : 0 ≤ (Q i i).re := (Complex.nonneg_iff.mp hq.diag_nonneg).1
  have hi := congrArg (fun M => (M i i).re) he
  simp only [Matrix.sub_apply,Complex.sub_re,Matrix.diagonal_apply_eq,Complex.ofReal_re] at hi
  unfold s
  split <;> simp <;> nlinarith

lemma rotate_square (U : unitaryGroup d ℂ) (P : Matrix d d ℂ) :
    (U.val * P * U.valᴴ)*(U.val * P * U.valᴴ) = U.val * (P*P) * U.valᴴ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U.valᴴ U.val,show U.valᴴ * U.val = 1 from U.2.1,Matrix.one_mul]

lemma sqrt_trace_bound {P Q : Matrix d d ℂ} (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    mass (P-Q) ≤ (P*P-Q*Q).traceNorm := by
  let h := hp.isHermitian.sub hq.isHermitian
  let U := star h.eigenvectorUnitary
  have he : U.val*P*U.valᴴ - U.val*Q*U.valᴴ =
      diagonal (fun i => (h.eigenvalues i:ℂ)) := by
    rw [← Matrix.sub_mul,← Matrix.mul_sub]
    exact h.conjStarAlgAut_star_eigenvectorUnitary
  have hb := positive_diff_diagonal (hp.mul_mul_conjTranspose_same U.val)
    (hq.mul_mul_conjTranspose_same U.val) _ he
  rw [← Matrix.sub_mul,← Matrix.mul_sub,rotate_square,rotate_square,rotate_square,
    ← Matrix.sub_mul,← Matrix.mul_sub,unitary_traceNorm,
    trace_mul_comm,← Matrix.mul_assoc,show U.valᴴ * U.val = 1 from U.2.1,Matrix.one_mul] at hb
  rw [mass,h.eq]
  exact hb

theorem lower (ρ σ : MState d) : 1 - rootFidelity ρ σ ≤ TrDistance ρ σ := by
  have hp : ρ.M.sqrt.mat.PosSemidef := HermitianMat.zero_le_iff.mp ρ.M.sqrt_nonneg
  have hq : σ.M.sqrt.mat.PosSemidef := HermitianMat.zero_le_iff.mp σ.M.sqrt_nonneg
  have h := sqrt_trace_bound hp hq
  rw [mass_sub,mass_trace,mass_trace,σ.M.sqrt.H.eq,ρ.M.sqrt_sq ρ.nonneg,σ.M.sqrt_sq σ.nonneg] at h
  have h1 : (ρ.M.sqrt.mat * σ.M.sqrt.mat).trace.re ≤ rootFidelity ρ σ :=
    (dual_unitary _).2 ⟨1, by simp⟩
  change 1 - rootFidelity ρ σ ≤ 1/2 * (ρ.M.mat-σ.M.mat).traceNorm
  linarith

theorem bures_le_sqrt (ρ σ : MState d) : bures ρ σ ≤ Real.sqrt (2 * TrDistance ρ σ) :=
  Real.sqrt_le_sqrt (by linarith [lower ρ σ])

/-- Dimension may vary arbitrarily with block length. -/
theorem error_equivalence (a : ℕ → Type) [∀ n, Fintype (a n)] [∀ n, DecidableEq (a n)]
    (ρ σ : ∀ n, MState (a n)) :
    Tendsto (fun n => TrDistance (ρ n) (σ n)) atTop (𝓝 0) ↔
    Tendsto (fun n => bures (ρ n) (σ n)) atTop (𝓝 0) := by
  constructor
  · intro ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
      (fun n => Real.sqrt_nonneg _) (fun n => bures_le_sqrt (ρ n) (σ n))
    simpa using ((tendsto_const_nhds (x := (2:ℝ))).mul ht).sqrt
  · intro ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => distance_nonneg _ _) (fun _ => trDistance_le_bures _ _)

end EC2.Error
