import EC2.ADistance
import QuantumInfo.ForMathlib.HermitianMat.Sqrt

/-!
A direct dimension-free comparison of the trace and Bures error
conventions. F below is root fidelity, not its square. The operational
argument does not depend on changing the error convention.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder
namespace EC2.Error

variable {d : Type} [Fintype d] [DecidableEq d]

def rootFidelity (ρ σ : MState d) :=
  (ρ.M.sqrt.mat * σ.M.sqrt.mat).traceNorm

def bures (ρ σ : MState d) := Real.sqrt (2 - 2 * rootFidelity ρ σ)

def mass (A : Matrix d d ℂ) := (A * Aᴴ).trace.re

lemma mass_trace (ρ : MState d) : mass ρ.M.sqrt.mat = 1 := by
  rw [mass,ρ.M.sqrt.H.eq,ρ.M.sqrt_sq ρ.nonneg]
  exact (HermitianMat.trace_eq_re_trace ρ.M).symm.trans ρ.tr

lemma mass_unitary (U : unitaryGroup d ℂ) (A : Matrix d d ℂ) :
    mass (U.val * A) = mass A := by
  rw [mass,mass,conjTranspose_mul,← Matrix.mul_assoc,
    trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,
    show U.valᴴ * U.val = 1 from U.2.1,Matrix.one_mul]

lemma mass_entries (A : Matrix d d ℂ) : mass A = ∑ p : d × d, ‖A p.1 p.2‖ ^ 2 := by
  simp only [mass,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.re_sum,Fintype.sum_prod_type,← Complex.normSq_eq_norm_sq,Complex.star_def,
    Complex.mul_conj,Complex.ofReal_re]

lemma mass_nonneg (A : Matrix d d ℂ) : 0 ≤ mass A := by
  rw [mass_entries]; positivity

lemma product_bound (A B : Matrix d d ℂ) :
    (A * Bᴴ).traceNorm ≤ Real.sqrt (mass A) * Real.sqrt (mass B) := by
  obtain ⟨U,hU⟩ := (dual_unitary (A*Bᴴ)).1
  rw [← hU,← Matrix.mul_assoc,← mass_unitary U A,mass_entries,mass_entries]
  apply le_trans _ (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun p : d × d => ‖(U.val * A) p.1 p.2‖) (fun p => ‖B p.1 p.2‖))
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.re_sum,Fintype.sum_prod_type]
  apply Finset.sum_le_sum; intro i _
  apply Finset.sum_le_sum; intro j _
  exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul,norm_star])

lemma align (ρ σ : MState d) : ∃ A B : Matrix d d ℂ,
    A*Aᴴ = ρ.m ∧ B*Bᴴ = σ.m ∧ (A*Bᴴ).trace.re = rootFidelity ρ σ := by
  obtain ⟨U,hU⟩ := (dual_unitary (σ.M.sqrt.mat*ρ.M.sqrt.mat)).1
  have hf : (σ.M.sqrt.mat*ρ.M.sqrt.mat).traceNorm = rootFidelity ρ σ := by
    rw [← traceNorm_conjTranspose,conjTranspose_mul,ρ.M.sqrt.H.eq,σ.M.sqrt.H.eq]
    rfl
  rw [hf] at hU
  refine ⟨ρ.M.sqrt.mat * U.val,σ.M.sqrt.mat,?_,?_,?_⟩
  · rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc ρ.M.sqrt.mat U.val,
      show U.val * U.valᴴ = 1 from U.2.2,Matrix.mul_one,ρ.M.sqrt.H.eq]
    exact ρ.M.sqrt_sq ρ.nonneg
  · rw [σ.M.sqrt.H.eq];exact σ.M.sqrt_sq σ.nonneg
  · rw [σ.M.sqrt.H.eq, Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]
    exact hU

lemma trace_cross (A B : Matrix d d ℂ) : (B*Aᴴ).trace.re = (A*Bᴴ).trace.re := by
  rw [← show (A*Bᴴ)ᴴ = B*Aᴴ by simp]
  rw [Matrix.trace_conjTranspose]; rfl

lemma mass_add (A B : Matrix d d ℂ) :
    mass (A+B) = mass A + mass B + 2*(A*Bᴴ).trace.re := by
  simp only [mass,conjTranspose_add,Matrix.add_mul,Matrix.mul_add,
    trace_add,Complex.add_re,trace_cross A B]
  ring

lemma mass_sub (A B : Matrix d d ℂ) :
    mass (A-B) = mass A + mass B - 2*(A*Bᴴ).trace.re := by
  simp only [mass,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,
    trace_sub,Complex.sub_re,trace_cross A B]
  ring

lemma diff_bound (A B : Matrix d d ℂ) :
    (A*Aᴴ-B*Bᴴ).traceNorm ≤ Real.sqrt (mass (A-B))*Real.sqrt (mass (A+B)) := by
  have he : (A-B)*(A+B)ᴴ+(A+B)*(A-B)ᴴ = (2:ℂ) • (A*Aᴴ-B*Bᴴ) := by
    simp only [conjTranspose_add,conjTranspose_sub,Matrix.sub_mul,Matrix.add_mul,
      Matrix.mul_add,Matrix.mul_sub,two_smul]
    abel
  have h := Matrix.traceNorm_add_le ((A-B)*(A+B)ᴴ) ((A+B)*(A-B)ᴴ)
  rw [he,Matrix.traceNorm_smul,Complex.norm_ofNat] at h
  nlinarith [product_bound (A-B) (A+B), product_bound (A+B) (A-B)]

lemma rootFidelity_nonneg (ρ σ : MState d) : 0 ≤ rootFidelity ρ σ :=
  Matrix.traceNorm_nonneg _

theorem upper (ρ σ : MState d) : TrDistance ρ σ ≤ Real.sqrt (1 - rootFidelity ρ σ ^ 2) := by
  obtain ⟨A,B,ha,hb,he⟩ := align ρ σ
  have ha' : mass A = 1 := by
    change (A * Aᴴ).trace.re = 1
    rw [ha]; exact (HermitianMat.trace_eq_re_trace ρ.M).symm.trans ρ.tr
  have hb' : mass B = 1 := by
    change (B * Bᴴ).trace.re = 1
    rw [hb]; exact (HermitianMat.trace_eq_re_trace σ.M).symm.trans σ.tr
  rw [TrDistance,← ha,← hb]
  refine le_trans (mul_le_mul_of_nonneg_left (diff_bound A B) (by norm_num : (0:ℝ) ≤ 1/2)) ?_
  rw [← Real.sqrt_mul (mass_nonneg _),mass_sub,mass_add,ha',hb',he,
    show (1+1-2*rootFidelity ρ σ)*(1+1+2*rootFidelity ρ σ) = 4*(1-rootFidelity ρ σ^2)
      by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num
  linarith

theorem trDistance_le_bures (ρ σ : MState d) : TrDistance ρ σ ≤ bures ρ σ := by
  apply (upper ρ σ).trans
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (1-rootFidelity ρ σ)])

end EC2.Error
