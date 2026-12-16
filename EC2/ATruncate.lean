import EC2.AClose
import EC2.APrepare
import EC2.WPure

/-!
A Schmidt cutoff on the actual ket. If no eigenvalue survives, a product
ket replaces it. The bound includes this case and all zero eigenvalues.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Matrix
open Matrix Finset
namespace EC2.Operational

variable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

def survive (D : ℕ) (p : ProbDistribution a) :=
  Finset.univ.filter fun i => 1 ≤ (D : ℝ) * (p i : ℝ)

def discarded (D : ℕ) (p : ProbDistribution a) : ℝ :=
  ∑ i, if (D : ℝ) * (p i : ℝ) < 1 then (p i : ℝ) else 0

theorem discarded_nonneg (D : ℕ) (p : ProbDistribution a) : 0 ≤ discarded D p := by
  apply sum_nonneg
  intro i _
  split
  · exact (p i).zero_le_coe
  · exact le_rfl

theorem survive_mass (D : ℕ) (p : ProbDistribution a) :
    (∑ i ∈ survive D p, (p i : ℝ)) + discarded D p = 1 := by
  rw [survive, sum_filter, discarded, ← sum_add_distrib]
  conv_rhs => rw [← p.normalized]
  apply sum_congr rfl
  intro i _
  rcases lt_or_ge ((D:ℝ)*(p i : ℝ)) 1 with h|h
  · simp [h, h.not_ge]
  · simp [h,h.not_gt]

theorem survive_card (D : ℕ) (p : ProbDistribution a) : (survive D p).card ≤ D := by
  have hs := survive_mass D p
  have ht : (∑ i ∈ survive D p, (p i : ℝ)) ≤ 1 :=
    le_trans (le_add_of_nonneg_right (discarded_nonneg D p)) hs.le
  have hu : ((survive D p).card : ℝ) ≤ D := calc
    _ = ∑ _i ∈ survive D p, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ survive D p, (D:ℝ) * (p i : ℝ) :=
      sum_le_sum fun _ hi => (mem_filter.mp hi).2
    _ = (D:ℝ) * ∑ i ∈ survive D p, (p i : ℝ) := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ht
  exact_mod_cast hu

lemma matrixWeight_unitary (U : Matrix.unitaryGroup a ℂ) (Z : Matrix a b ℂ) :
    matrixWeight (U.val * Z) = matrixWeight Z := by
  apply Complex.ofReal_injective
  rw [← trace_gram_weight, ← trace_gram_weight, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc U.valᴴ, show U.valᴴ * U.val = 1 from U.2.1, Matrix.one_mul]

lemma row_decomposition (ψ : Ket (a × b)) :
    let p := (MState.pure ψ).traceRight.spectrum
    ∃ U : Matrix.unitaryGroup a ℂ, ∃ R : Matrix a b ℂ, coefficientMatrix ψ = U.val * R ∧
      ∀ i, ∑ j, Complex.normSq (R i j) = (p i : ℝ) := by
  let ρ := (MState.pure ψ).traceRight
  let U := ρ.M.H.eigenvectorUnitary
  let Z := coefficientMatrix ψ
  let R := U.valᴴ * Z
  have hU : U.val * U.valᴴ = 1 := U.2.2
  refine ⟨U,R,by rw [show R = U.valᴴ * Z from rfl, ← Matrix.mul_assoc, hU, Matrix.one_mul],?_⟩
  have ht : R * Rᴴ = diagonal (fun i => ((ρ.spectrum i : ℝ) : ℂ)) := by
    have hρ : Z * Zᴴ = ρ.m := (Wootters.pure_marginal_gram ψ).symm
    unfold R
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Z, hρ, ← Matrix.mul_assoc]
    have ht := ρ.M.H.conjStarAlgAut_star_eigenvectorUnitary
    change U.valᴴ * ρ.m * (U.valᴴ)ᴴ = _ at ht
    rw [Matrix.conjTranspose_conjTranspose] at ht
    exact ht
  intro i
  apply Complex.ofReal_injective
  have hi := congrArg (fun M : Matrix a a ℂ => M i i) ht
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.mul_conj] using hi

lemma row_mask_weight (R : Matrix a b ℂ) (p : ProbDistribution a)
    (hr : ∀ i, ∑ j, Complex.normSq (R i j) = (p i : ℝ)) (q : a → ℝ) :
    matrixWeight (diagonal (fun i => (q i : ℂ)) * R) = ∑ i, (q i)^2 * (p i : ℝ) := by
  simp [matrixWeight, Fintype.sum_prod_type, Matrix.diagonal_mul, map_mul,
    Complex.normSq_ofReal, ← Finset.mul_sum, hr, pow_two]

variable [Nonempty a] [Nonempty b]

theorem truncate (ψ : Ket (a × b)) {D : ℕ} (hD : 0 < D) :
    ∃ φ : Ket (a × b), (coefficientMatrix φ).rank ≤ D ∧
      TrDistance (MState.pure φ) (MState.pure ψ) ≤
        Real.sqrt (2 * discarded D (MState.pure ψ).traceRight.spectrum) := by
  let p := (MState.pure ψ).traceRight.spectrum
  let u := survive D p
  let w := ∑ i ∈ u, (p i : ℝ)
  have hm : w + discarded D p = 1 := survive_mass D p
  have hw : 0 ≤ w := sum_nonneg fun _ _ => Prob.zero_le_coe
  have hw' : w ≤ 1 := by linarith [discarded_nonneg D p]
  rcases hw.eq_or_lt with hz|hp
  · let x : Ket a := default
    let y : Ket b := default
    refine ⟨x.prod y,(Matrix.rank_vecMulVec_le x.vec y.vec).trans hD,?_⟩
    have h1 : discarded D p = 1 := by linarith
    refine (distance_le_one _ _).trans ?_
    change (1:ℝ) ≤ Real.sqrt (2 * discarded D p)
    rw [h1]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  obtain ⟨U,R,hZ,hr⟩ := row_decomposition ψ
  let c := (Real.sqrt w)⁻¹
  let q : a → ℝ := fun i => if i ∈ u then c else 0
  let M := diagonal (fun i => (q i : ℂ))
  let T := U.val * (M * R)
  have he : c^2 * w = 1 := by
    rw [show c = (Real.sqrt w)⁻¹ from rfl, inv_pow, Real.sq_sqrt hp.le,
      inv_mul_cancel₀ hp.ne']
  have he' : c * w = Real.sqrt w := by
    unfold c
    field_simp
    rw [Real.sq_sqrt hp.le]
  have ht : matrixWeight T = 1 := by
    rw [show T = U.val * (M * R) from rfl, matrixWeight_unitary, row_mask_weight R p hr q]
    conv_rhs => rw [← he]
    unfold w
    rw [Finset.mul_sum]
    have hsu : (∑ i ∈ u, c^2 * (p i : ℝ)) =
        ∑ i, if i ∈ u then c^2 * (p i : ℝ) else 0 := by simp [← sum_filter]
    rw [hsu]
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ u <;> simp [q,h]
  refine ⟨ketOfMatrix T ht,?_,?_⟩
  · change T.rank ≤ D
    refine (Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_mul_le_left _ _).trans ?_)
    rw [Matrix.rank_diagonal, Fintype.card_subtype]
    apply le_trans _ (survive_card D p)
    apply Finset.card_le_card
    intro i hi
    by_contra hn
    have hit : (q i : ℂ) ≠ 0 := (mem_filter.mp hi).2
    exact hit (by simp [q,show i ∉ u from hn])
  · rw [distance_symm]
    refine (pure_distance _ _).trans (Real.sqrt_le_sqrt ?_)
    change matrixWeight (coefficientMatrix ψ - T) ≤ 2 * discarded D p
    have hd : coefficientMatrix ψ - T =
        U.val * (diagonal (fun i => ((1 - q i : ℝ) : ℂ)) * R) := by
      have hh : diagonal (fun i => ((1 - q i : ℝ) : ℂ)) = (1 : Matrix a a ℂ) - M := by
        ext i j
        by_cases h : i = j <;> simp [h,M]
      rw [hh, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, hZ]
    rw [hd, matrixWeight_unitary, row_mask_weight R p hr]
    have hq : (∑ i, (1 - q i)^2 * (p i : ℝ)) =
        (∑ i, (p i : ℝ)) + (c^2 - 2*c) * w := by
      unfold w
      rw [Finset.mul_sum]
      have hs : (∑ i ∈ u, (c^2 - 2*c) * (p i : ℝ)) =
          ∑ i, if i ∈ u then (c^2 - 2*c) * (p i : ℝ) else 0 := by simp [← sum_filter]
      rw [hs, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      by_cases h : i ∈ u <;> simp [q,h] <;> ring
    rw [hq, p.normalized]
    have hs : w ≤ Real.sqrt w := Real.le_sqrt_of_sq_le (by nlinarith)
    nlinarith

end EC2.Operational
