import EC2.WPlane

/-!
# Ordered Autonne–Takagi factorization, including zero singular values

A real linear functional with strictly decreasing positive weights attains
its maximum on the unitary congruence orbit.  Test the maximum first with
diagonal phases, then with real and imaginary elementary rotations.  This
argument neither inverts the symmetric matrix nor supposes simple spectrum.
-/
noncomputable section
open scoped Matrix ComplexConjugate
open Matrix Finset
set_option backward.isDefEq.respectTransparency false
namespace EC2.Wootters

lemma linear_term_zero (L R : ℝ)
    (h : ∀ a b : ℝ, a^2 + b^2 = 1 → 2*a*b*L ≤ b^2*R) : L = 0 := by
  have he (t : ℝ) : 2*t*L ≤ t^2*R := by
    let a := (Real.sqrt (1 + t^2))⁻¹
    have ha : 0 < a := by unfold a; positivity
    have hs : a^2 + (a*t)^2 = 1 := by
      have hi : (1 + t^2) ≠ 0 := by positivity
      calc
        _ = a^2 * (1+t^2) := by ring
        _ = 1 := by simp only [a, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 1+t^2), inv_mul_cancel₀ hi]
    have ht := h a (a*t) hs
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos ha)).mp
    linarith only [ht]
  by_contra hL
  have hD : 0 < |R|+1 := by positivity
  have ht := he (L/(|R|+1))
  field_simp at ht
  nlinarith [mul_pos (sq_pos_of_ne_zero hL)
    (show 0 < 2*(|R|+1)-R by linarith [le_abs_self R, abs_nonneg R])]

variable {n : ℕ}

def wt (i : Fin n) : ℝ := n - (i.val : ℝ)
lemma wt_pos (i : Fin n) : 0 < wt i := by
  rw [wt, sub_pos]; exact_mod_cast i.isLt

lemma wt_lt {i j : Fin n} (h : i < j) : wt j < wt i := by
  rw [wt, wt]
  exact sub_lt_sub_left (by exact_mod_cast (show i.val < j.val from h)) _

lemma wt_ne {i j : Fin n} (h : i ≠ j) : wt i ≠ wt j := by
  rcases lt_or_gt_of_ne h with hlt|hgt
  · exact (wt_lt hlt).ne'
  · exact (wt_lt hgt).ne

def score (S : Matrix (Fin n) (Fin n) ℂ) := ∑ i, wt i * (S i i).re

def MaximalTurn (S : Matrix (Fin n) (Fin n) ℂ) :=
  ∀ U ∈ Matrix.unitaryGroup (Fin n) ℂ, score (turn S U) ≤ score S

lemma exists_maximal (S : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ, MaximalTurn (turn S U) := by
  have hc : Continuous (fun U => score (turn S U)) := by
    unfold score turn
    fun_prop
  obtain ⟨U,hU,hmax⟩ := (unitary_compact (Fin n) ℂ).exists_isMaxOn
    ⟨1,(Matrix.unitaryGroup (Fin n) ℂ).one_mem⟩ hc.continuousOn
  refine ⟨U, hU, ?_⟩
  intro V hV
  rw [← turn_mul]
  exact hmax ((Matrix.unitaryGroup (Fin n) ℂ).mul_mem hU hV)

lemma phase_align (z : ℂ) : ∃ w : ℂ, ‖w‖ = 1 ∧ w*z*w = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1,norm_one,by simp [hz]⟩
  obtain ⟨w,hw,hs⟩ := sqrt_phase ((‖z‖:ℂ)/z)
    (by rw [norm_div, Complex.norm_real,Real.norm_eq_abs,abs_norm,div_self (norm_ne_zero_iff.mpr hz)])
  exact ⟨w,hw,by rw [show w*z*w = z*w^2 by ring, hs, mul_div_cancel₀ _ hz]⟩

variable {S : Matrix (Fin n) (Fin n) ℂ}

lemma MaximalTurn.diag_positive (h : MaximalTurn S) (i : Fin n) :
    S i i = (‖S i i‖ : ℂ) := by
  choose d hd hphase using fun k => phase_align (S k k)
  have hs := h _ (unitary_diag d hd)
  unfold score at hs
  simp only [turn_diagonal, hphase, Complex.ofReal_re] at hs
  have hle (k : Fin n) : wt k * (S k k).re ≤ wt k * ‖S k k‖ :=
    mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (wt_pos _).le
  have he : (S i i).re = ‖S i i‖ := by
    by_contra hne
    have ht := mul_lt_mul_of_pos_left (lt_of_le_of_ne (Complex.re_le_norm _) hne) (wt_pos i)
    exact not_lt_of_ge hs (Finset.sum_lt_sum (fun k _ => hle k) ⟨i,mem_univ i,ht⟩)
  apply Complex.ext
  · exact he
  · rw [Complex.ofReal_im]
    have hn := Complex.normSq_eq_norm_sq (S i i)
    rw [Complex.normSq_apply] at hn
    nlinarith [congrArg (fun x : ℝ => x^2) he]

lemma MaximalTurn.pair (h : MaximalTurn S) {i j : Fin n} (hij : i ≠ j)
    (a b : ℂ) (ha : star a = a) (hab : a^2 + star b*b = 1) :
    wt i * (S i i*a^2 + (S i j+S j i)*a*b + S j j*b^2).re +
    wt j * (S j j*a^2 - (S i j+S j i)*a*star b + S i i*(star b)^2).re ≤
    wt i * (S i i).re + wt j * (S j j).re := by
  rw [← turn_i i j a b S, ← turn_j hij a b S]
  apply sum_pair_le i j hij ?_ (h _ (plane_mem hij ha hab))
  intro k hki hkj
  rw [turn_k hki hkj]

lemma MaximalTurn.diag_order (h : MaximalTurn S) {i j : Fin n} (hij : i < j) :
    (S j j).re ≤ (S i i).re := by
  have hp := h.pair hij.ne 0 1 (by simp) (by norm_num)
  simp at hp
  exact (mul_le_mul_iff_right₀ (sub_pos.mpr (wt_lt hij))).mp (by linarith)

lemma MaximalTurn.off (h : MaximalTurn S) (hs : Sᵀ = S)
    {i j : Fin n} (hij : i ≠ j) : S i j = 0 := by
  have hji : S j i = S i j := congrFun (congrFun hs i) j
  have hr : (wt i - wt j) * (S i j).re = 0 := by
    apply linear_term_zero _ ((wt i - wt j) * ((S i i).re - (S j j).re))
    intro a b hab
    have ht := h.pair hij (a:ℂ) (b:ℂ) (by simp) (by
      rw [Complex.star_def, Complex.conj_ofReal, ← sq]
      exact_mod_cast hab)
    rw [hji] at ht
    simp only [Complex.star_def, Complex.conj_ofReal, sq, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, sub_zero, add_zero, zero_add] at ht
    linear_combination ht - (wt i * (S i i).re + wt j * (S j j).re) * hab
  have hi : -(wt i + wt j) * (S i j).im = 0 := by
    apply linear_term_zero _ ((wt i + wt j) * ((S i i).re + (S j j).re))
    intro a b hab
    have ht := h.pair hij (a:ℂ) ((b:ℂ)*Complex.I) (by simp) (by
      simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
      rw [show ((b:ℂ) * -Complex.I) * (b*Complex.I) = (b:ℂ)^2 by
        linear_combination -(b:ℂ)^2 * Complex.I_sq]
      exact_mod_cast hab)
    rw [hji] at ht
    simp only [Complex.star_def, sq, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, zero_mul, sub_zero, add_zero, zero_add] at ht
    linear_combination ht - (wt i * (S i i).re + wt j * (S j j).re) * hab
  exact Complex.ext ((mul_eq_zero.mp hr).resolve_left (sub_ne_zero.mpr (wt_ne hij)))
    ((mul_eq_zero.mp hi).resolve_left (neg_ne_zero.mpr (add_pos (wt_pos i) (wt_pos j)).ne'))

/-- Takagi factorization in descending order. -/
theorem takagi (S : Matrix (Fin n) (Fin n) ℂ) (hs : Sᵀ = S) :
    ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ, ∃ d : Fin n → ℝ,
      (∀ i, 0 ≤ d i) ∧ Antitone d ∧
        turn S U = diagonal (fun i => (d i : ℂ)) := by
  obtain ⟨U,hU,h⟩ := exists_maximal S
  refine ⟨U,hU,fun i => ‖turn S U i i‖,fun i => norm_nonneg _,?_,?_⟩
  · intro i j hij
    rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    have hh := h.diag_order hij
    rw [h.diag_positive i, h.diag_positive j, Complex.ofReal_re, Complex.ofReal_re] at hh
    exact hh
  · ext i j
    by_cases hij : i = j
    · subst j
      rw [diagonal_apply_eq]
      exact h.diag_positive i
    · rw [diagonal_apply_ne _ hij]
      exact h.off (turn_symm hs U) hij

end EC2.Wootters
