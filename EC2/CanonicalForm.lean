import EC2.CanonicalExact

/-!
Standalone forms (14) and (21). The first uses an explicit change of
purification basis and compatible phases, with no division by amplitudes.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped Matrix ComplexConjugate
namespace EC2.Closed
open ConcurrenceAlgebra ConcurrenceBloch ConcurrenceReduction

lemma compatible_phases (l s t r : ℂ) :
    ∃ (α β : ℂ) (γ : Q → ℂ), (∀ k, γ k * conj (γ k) = 1) ∧
    l * γ 0 = (‖l‖ : ℂ) ∧
    phaseOf α * s * γ 1 = (‖s‖ : ℂ) ∧
    (phaseOf α * phaseOf β) * t * γ 0 = (‖t‖ : ℂ) ∧
    (phaseOf α * phaseOf β) * r * γ 1 = (‖r‖ : ℂ) := by
  let x := conj (phaseOf l)
  let y := conj (phaseOf r) * phaseOf t * x
  let a := conj (phaseOf s) * conj y
  let b := conj (phaseOf t) * conj x * conj a
  have hx : ‖x‖ = 1 := by simp [x]
  have hy : ‖y‖ = 1 := by simp [y,hx]
  have ha : ‖a‖ = 1 := by simp [a,hy]
  have hb : ‖b‖ = 1 := by simp [b,ha,hx]
  have hp (z : ℂ) (h : ‖z‖ = 1) : z*conj z = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h];norm_num
  have hab : a*b = conj (phaseOf t) * conj x := by
    unfold b
    rw [show a * (conj (phaseOf t) * conj x * conj a) =
      (conj (phaseOf t) * conj x) * (a * conj a) by ring,hp a ha,mul_one]
  refine ⟨a,b,![x,y],?_,mul_conj_phaseOf l,?_,?_,?_⟩
  · intro k;fin_cases k
    · exact hp x hx
    · exact hp y hy
  · change phaseOf a * s * y = _
    rw [phaseOf_of_norm_one ha,show a*s*y = (s*conj (phaseOf s))*(y*conj y) by unfold a;ring,
      hp y hy,mul_one,mul_conj_phaseOf]
  · change (phaseOf a * phaseOf b) * t * x = _
    rw [phaseOf_of_norm_one ha,phaseOf_of_norm_one hb,hab,
      show conj (phaseOf t) * conj x * t * x = (t*conj (phaseOf t))*(x*conj x) by ring,
      hp x hx,mul_one,mul_conj_phaseOf]
  · change (phaseOf a * phaseOf b) * r * y = _
    rw [phaseOf_of_norm_one ha,phaseOf_of_norm_one hb,hab,
      show conj (phaseOf t) * conj x * r * y =
        (r*conj (phaseOf r))*(x*conj x)*(phaseOf t*conj (phaseOf t)) by unfold y;ring,
      hp x hx,phaseOf_mul_conj,mul_one,mul_one,mul_conj_phaseOf]

lemma phase_rows (ρ : MState (Q × Q)) (Z : Matrix (Q × Q) Q ℂ) (hZ : Z * Zᴴ = ρ.m)
    (α β : ℂ) (γ : Q → ℂ) (hγ : ∀ k, γ k * conj (γ k) = 1) :
    let F : Matrix (Fin 4) Q ℂ := fun i k =>
      (phaseDiagonal α (twoQubitIndex i).1 * phaseDiagonal β (twoQubitIndex i).2) *
        Z (twoQubitIndex i) k * γ k
    F * Fᴴ = twoQubitMatrix (localConj ρ (phaseUnitary α) (phaseUnitary β)) := by
  ext i j
  rw [twoQubitMatrix_localConj_phase,twoQubitMatrix,← hZ]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,map_mul,
    Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  have he (a b c d : ℂ) : a*b*γ k*(c*d*conj (γ k)) = a*(b*d)*c := by
    rw [show a*b*γ k*(c*d*conj (γ k)) = (a*(b*d)*c)*(γ k*conj (γ k)) by ring,hγ,mul_one]
  exact he _ _ _ _

/-- The canonical two-column factor exists for every rank-at-most-two
state with 01 in its kernel, including the L = 0 case. -/
theorem canonical_on_face (ρ : MState (Q × Q)) (hrank : ρ.m.rank ≤ 2)
    (hzero : ρ.m (0,1) (0,1) = 0) :
    ∃ (α β : ℂ) (L u v s t r : ℝ), 0 ≤ L ∧ 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ r ∧
      twoQubitMatrix (localConj ρ (phaseUnitary α) (phaseUnitary β)) =
        canonicalDensity L u v s t r := by
  obtain ⟨Z,hZ⟩ := ConcurrenceReduction.exists_rank_le_factor ρ.M ρ.nonneg hrank
  have hz : ∀ j, Z (0,1) j = 0 := gram_two_row_zero Z (0,1) (by rw [hZ];exact hzero)
  obtain ⟨U,hU⟩ := exists_qubit_row_alignment (fun j => Z (0,0) j)
  let R := Z * U.val
  have hR : R * Rᴴ = ρ.m := (Wootters.gram_unitary Z U.2).trans hZ
  have hzR : ∀ j, R (0,1) j = 0 := fun j => by simp [R,Matrix.mul_apply,hz]
  have hR01 : R (0,0) 1 = 0 := by simpa [R,Matrix.mul_apply,Fin.sum_univ_two] using hU
  obtain ⟨α,β,γ,hγ,hl,hs,ht,hr⟩ :=
    compatible_phases (R (0,0) 0) (R (1,0) 1) (R (1,1) 0) (R (1,1) 1)
  let z := phaseOf α * R (1,0) 0 * γ 0
  refine ⟨α,β,_,z.re,z.im,_,_,_,norm_nonneg (R (0,0) 0),norm_nonneg (R (1,0) 1),
    norm_nonneg (R (1,1) 0),norm_nonneg (R (1,1) 1),?_⟩
  rw [← phase_rows ρ R hR α β γ hγ,canonicalDensity]
  have he : (z.re:ℂ) + Complex.I * (z.im:ℂ) = z := by rw [mul_comm,Complex.re_add_im]
  rw [he]
  have hf : (fun (i : Fin 4) (k : Q) =>
      (phaseDiagonal α (twoQubitIndex i).1 * phaseDiagonal β (twoQubitIndex i).2) *
        R (twoQubitIndex i) k * γ k) =
    canonicalFactor ‖R (0,0) 0‖ z ‖R (1,0) 1‖ ‖R (1,1) 0‖ ‖R (1,1) 1‖ := by
    funext i k
    fin_cases i <;> fin_cases k <;> simp [canonicalFactor,twoQubitIndex,phaseDiagonal,
      hR01,hzR,hl,hs,ht,hr,z]
  rw [hf]

theorem canonical_form (ρ : MState (Q × Q)) (hrank : ρ.m.rank ≤ 2) :
    ∃ (U V : unitaryGroup Q ℂ) (α β : ℂ) (L u v s t r : ℝ),
      0 ≤ L ∧ 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ r ∧
      twoQubitMatrix (localConj (localConj ρ U V) (phaseUnitary α) (phaseUnitary β)) =
        canonicalDensity L u v s t r := by
  obtain ⟨U,V,hzero⟩ := rank_le_two_exists_local_kernel_face ρ hrank
  exact ⟨U,V,canonical_on_face _ ((rank_localConj_le ρ U V).trans hrank) hzero⟩

/-- The matrix displayed in (21), with its actual computational entries. -/
theorem zero_face_form (ρ : MState (Q × Q))
    (ha : twoQubitMatrix ρ 0 2 + twoQubitMatrix ρ 1 3 = 0)
    (hb : twoQubitMatrix ρ 0 1 + twoQubitMatrix ρ 2 3 = 0)
    (hw : twoQubitMatrix ρ 0 3 = 0) (hz : twoQubitMatrix ρ 1 2 = 0) :
    ∃ (α β γ δ : ℝ) (x y : ℂ), twoQubitMatrix ρ =
      !![(α:ℂ),x,y,0;conj x,(β:ℂ),0,-y;conj y,0,(γ:ℂ),-x;0,-conj y,-conj x,(δ:ℂ)] := by
  let M := twoQubitMatrix ρ
  have hs (i j : Fin 4) : M j i = conj (M i j) :=
    (congrArg (fun A : Mat4 => A j i) (qubitHermitian ρ).H.eq).symm
  have hd (i : Fin 4) : ((M i i).re : ℂ) = M i i := by
    apply Complex.ext
    · rfl
    · exact (state_diagonal_im_zero ρ (twoQubitIndex i)).symm
  have h1 : M 1 3 = - M 0 2 := by unfold M;linear_combination ha
  have h2 : M 2 3 = - M 0 1 := by unfold M;linear_combination hb
  change M 0 3 = 0 at hw
  change M 1 2 = 0 at hz
  refine ⟨(M 0 0).re,(M 1 1).re,(M 2 2).re,(M 3 3).re,M 0 1,M 0 2,?_⟩
  change M = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hd,hs 0 1,hs 0 2,hs 0 3,hs 1 2,hs 1 3,hs 2 3,
    hw,hz,h1,h2]

end EC2.Closed
