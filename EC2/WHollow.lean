import EC2.WPlane
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Balancing a real quadratic form

Orthogonal congruence of any traceless real matrix can make its diagonal
zero.  This also works without any symmetry assumption.  Minimize the sum
of the diagonal squares, then replace two unequal entries by their mean.
-/
noncomputable section
open Matrix Finset
open scoped Matrix ComplexConjugate
set_option backward.isDefEq.respectTransparency false
namespace EC2.Wootters

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma mean_rotation (x y z : ℝ) :
    ∃ a b : ℝ, a^2 + b^2 = 1 ∧
      x*a^2 + z*a*b + y*b^2 = (x+y)/2 ∧
      y*a^2 - z*a*b + x*b^2 = (x+y)/2 := by
  let f := fun t : ℝ =>
    x*(Real.cos t)^2 + z*(Real.cos t)*(Real.sin t) + y*(Real.sin t)^2
  have hc : Continuous f := by unfold f; fun_prop
  have h₀ : f 0 = x := by simp [f]
  have h₁ : f (Real.pi/2) = y := by simp [f]
  have hm : (x+y)/2 ∈ Set.range f := by
    rcases le_total x y with h|h
    · apply intermediate_value_univ 0 (Real.pi/2) hc
      rw [h₀,h₁]
      constructor <;> linarith
    · apply intermediate_value_univ (Real.pi/2) 0 hc
      rw [h₀,h₁]
      constructor <;> linarith
  obtain ⟨t,ht⟩ := hm
  have hn := Real.sin_sq_add_cos_sq t
  refine ⟨Real.cos t,Real.sin t,by linarith,ht,?_⟩
  unfold f at ht
  linear_combination (x+y)*hn - ht

def squareScore (S : Matrix ι ι ℝ) := ∑ i, (S i i)^2

lemma min_diag_pair {S : Matrix ι ι ℝ}
    (h : ∀ U ∈ Matrix.unitaryGroup ι ℝ, squareScore S ≤ squareScore (turn S U))
    (i j : ι) : S i i = S j j := by
  by_cases hij : i = j
  · rw [hij]
  obtain ⟨a,b,hab,hi,hj⟩ := mean_rotation (S i i) (S j j) (S i j + S j i)
  have hu : plane i j a b ∈ Matrix.unitaryGroup ι ℝ :=
    plane_mem hij (star_trivial a) (by rw [star_trivial, ← sq]; exact hab)
  have hp := sum_pair_le i j hij (f := fun k => (S k k)^2)
    (g := fun k => (turn S (plane i j a b) k k)^2)
    (by intro k hki hkj; rw [turn_k hki hkj]) (h _ hu)
  rw [turn_i, turn_j hij, star_trivial, hi, hj] at hp
  nlinarith [sq_nonneg (S i i - S j j)]

theorem hollow (S : Matrix ι ι ℝ) (ht : S.trace = 0) :
    ∃ U ∈ Matrix.unitaryGroup ι ℝ, ∀ i, turn S U i i = 0 := by
  have hc : Continuous (fun U => squareScore (turn S U)) := by
    unfold squareScore turn
    fun_prop
  obtain ⟨U,hU,hmin⟩ := (unitary_compact ι ℝ).exists_isMinOn
    ⟨1,(Matrix.unitaryGroup ι ℝ).one_mem⟩ hc.continuousOn
  have hd : ∀ i j, turn S U i i = turn S U j j := by
    apply min_diag_pair
    intro V hV
    rw [← turn_mul]
    exact hmin ((Matrix.unitaryGroup ι ℝ).mul_mem hU hV)
  have htr : (turn S U).trace = 0 := by
    have hUU : U * Uᵀ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)
    rw [turn, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, one_mul, ht]
  refine ⟨U,hU,?_⟩
  intro i
  letI : Nonempty ι := ⟨i⟩
  change ∑ j, turn S U j j = 0 at htr
  have heq : ∑ j, turn S U j j = ∑ _j : ι, turn S U i i :=
    Finset.sum_congr rfl (fun j _ => hd j i)
  rw [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htr
  exact (mul_eq_zero.mp htr).resolve_left (by positivity)

/-- Real orthogonal changes of columns are also complex unitary changes. -/
def complexify (R : Matrix ι ι ℝ) : Matrix ι ι ℂ := R.map Complex.ofReal

@[simp] lemma complexify_apply (R : Matrix ι ι ℝ) (i j : ι) :
    complexify R i j = (R i j : ℂ) := rfl

lemma complexify_mem {R : Matrix ι ι ℝ} (hR : R ∈ Matrix.unitaryGroup ι ℝ) :
    complexify R ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hR ⊢
  ext i j
  have he := congrFun (congrFun hR i) j
  simp only [mul_apply, conjTranspose_apply, star_trivial, one_apply] at he
  simp only [mul_apply, complexify_apply, conjTranspose_apply, Complex.star_def,
    Complex.conj_ofReal, one_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum, he]
  split <;> simp

end EC2.Wootters
