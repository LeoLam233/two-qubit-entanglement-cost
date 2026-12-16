import EC2.Semantics

/-! Reconstruction from the actual local and joint Pauli traces, including
all imaginary parts, in the tensor ordering used by the manuscript. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped Matrix Kronecker ComplexConjugate ComplexOrder
namespace EC2.Closed
open ConcurrenceGeometry

def cart (i : Fin 3) : Vec3 := fun j => if j = i then 1 else 0
def pauli (i : Fin 3) : Matrix Q Q ℂ := Pauli.observable (cart i)
private def σ : Option (Fin 3) → Matrix Q Q ℂ
  | none => 1
  | some i => pauli i

private theorem kernel (a b c d : Q) :
    (∑ i, σ i a b * σ i c d) = if b = c ∧ a = d then (2:ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Fintype.sum_option,Fin.sum_univ_three,σ,pauli,cart,Pauli.observable,
      Complex.I_mul_I]

private theorem double_kernel (a b c d : Q × Q) :
    (∑ i, ∑ j, (σ i ⊗ₖ σ j) a b * (σ i ⊗ₖ σ j) c d) =
      if b = c ∧ a = d then (4:ℂ) else 0 := by
  rcases a with ⟨a,a'⟩
  rcases b with ⟨b,b'⟩
  rcases c with ⟨c,c'⟩
  rcases d with ⟨d,d'⟩
  simp only [Matrix.kronecker_apply,Prod.mk.injEq]
  have he (i j : Option (Fin 3)) :
      σ i a b * σ j a' b' * (σ i c d * σ j c' d') =
        (σ i a b * σ i c d) * (σ j a' b' * σ j c' d') := by ring
  simp_rw [he,← Finset.mul_sum,← Finset.sum_mul,kernel]
  split_ifs <;> norm_num <;> tauto

private theorem expansion (A : Matrix (Q × Q) (Q × Q) ℂ) :
    ∑ i, ∑ j, (A * (σ i ⊗ₖ σ j)).trace • (σ i ⊗ₖ σ j) = (4:ℂ) • A := by
  ext a b
  have aux (f : Option (Fin 3) → Option (Fin 3) → Q × Q → Q × Q → ℂ) :
      ∑ i, ∑ j, ∑ c, ∑ d, f i j c d = ∑ c, ∑ d, ∑ i, ∑ j, f i j c d := by
    simpa only [Fintype.sum_prod_type] using
      (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun (x : Option (Fin 3) × Option (Fin 3)) (y : (Q × Q) × (Q × Q)) =>
          f x.1 x.2 y.1 y.2))
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.trace,Matrix.diag,Matrix.mul_apply,
    Finset.sum_mul,mul_assoc]
  rw [aux]
  simp_rw [← Finset.mul_sum,double_kernel]
  simp [ite_and, mul_ite, mul_comm]

private theorem real_coeff (ρ : MState (Q × Q)) (i j : Option (Fin 3)) :
    (ρ.m * (σ i ⊗ₖ σ j)).trace = ((ρ.m * (σ i ⊗ₖ σ j)).trace.re : ℂ) := by
  have hs (k : Option (Fin 3)) : (σ k)ᴴ = σ k := by
    cases k with
    | none => simp [σ]
    | some k => exact (Pauli.observable_hermitian _).eq
  symm
  apply Complex.conj_eq_iff_re.mp
  rw [← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,kroneckerMap_conjTranspose,
    hs,hs,ρ.psd.isHermitian.eq,trace_mul_comm]

private theorem coeff_left (ρ : MState (Q × Q)) (i : Fin 3) :
    (ρ.m * (σ (some i) ⊗ₖ σ none)).trace = (marginalBlochA ρ i : ℂ) := by
  rw [real_coeff]
  change ((ρ.m * (Pauli.observable (cart i) ⊗ₖ (1 : Matrix Q Q ℂ))).trace.re : ℂ) = _
  rw [pauli_expectation_left]
  fin_cases i <;> simp [dot3,cart]

private theorem coeff_right (ρ : MState (Q × Q)) (i : Fin 3) :
    (ρ.m * (σ none ⊗ₖ σ (some i))).trace = (marginalBlochB ρ i : ℂ) := by
  rw [real_coeff]
  change ((ρ.m * ((1 : Matrix Q Q ℂ) ⊗ₖ Pauli.observable (cart i))).trace.re : ℂ) = _
  rw [pauli_expectation_right]
  fin_cases i <;> simp [dot3,cart]

private theorem coeff_joint (ρ : MState (Q × Q)) (i j : Fin 3) :
    (ρ.m * (σ (some i) ⊗ₖ σ (some j))).trace = (correlationMatrix ρ i j : ℂ) := by
  rw [real_coeff]
  change ((ρ.m * (Pauli.observable (cart i) ⊗ₖ Pauli.observable (cart j))).trace.re : ℂ) = _
  rw [pauli_expectation_joint]
  fin_cases i <;> fin_cases j <;> simp [dot3,cart,Matrix.mulVec,dotProduct]

private theorem observable_sum (v : Vec3) :
    (∑ i, (v i : ℂ) • pauli i) = Pauli.observable v := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three,pauli,cart,Pauli.observable] <;> ring

/-- Manuscript lines 227–233, in the actual tensor basis. -/
theorem bloch_decomposition (ρ : MState (Q × Q)) :
    ρ.m = (1/4:ℂ) •
      (1 + Pauli.observable (marginalBlochA ρ) ⊗ₖ (1 : Matrix Q Q ℂ) +
        (1 : Matrix Q Q ℂ) ⊗ₖ Pauli.observable (marginalBlochB ρ) +
        ∑ i, ∑ j, (correlationMatrix ρ i j:ℂ) • (pauli i ⊗ₖ pauli j)) := by
  have h := expansion ρ.m
  have h0 : (ρ.m * (σ none ⊗ₖ σ none)).trace = 1 := by
    rw [show σ none = 1 from rfl,one_kronecker_one,mul_one,ρ.tr']
  simp only [Fintype.sum_option,coeff_left,coeff_right,coeff_joint,h0,one_smul,
    Finset.sum_add_distrib] at h
  simp only [σ,one_kronecker_one] at h
  have hA (v : Vec3) : ∑ i, (v i:ℂ) • (pauli i ⊗ₖ (1 : Matrix Q Q ℂ)) =
      Pauli.observable v ⊗ₖ (1 : Matrix Q Q ℂ) := by
    rw [← observable_sum]
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.kronecker_apply,
      Finset.sum_mul,mul_assoc]
  have hB (v : Vec3) : ∑ i, (v i:ℂ) • ((1 : Matrix Q Q ℂ) ⊗ₖ pauli i) =
      (1 : Matrix Q Q ℂ) ⊗ₖ Pauli.observable v := by
    rw [← observable_sum]
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.kronecker_apply,
      Finset.mul_sum,mul_left_comm]
  rw [hA,hB] at h
  rw [show (1/4:ℂ) = (4:ℂ)⁻¹ by ring,eq_inv_smul_iff₀ (by norm_num : (4:ℂ) ≠ 0),← h]
  abel

end EC2.Closed
