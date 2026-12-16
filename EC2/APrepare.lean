import EC2.ARankEntropy

/-!
An explicit one-message protocol from a maximally entangled state. Alice
measures a cyclic shift and a sign word together with the ensemble label;
Bob applies the corresponding isometry. The sign average deletes off-diagonal
entries; the shift average replaces the diagonal by its trace.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Matrix
open Matrix
namespace EC2.Operational

abbrev SignWord (D : ℕ) := Fin D → Bool
variable {D a b : ℕ}
def phase (s : SignWord D) (i : Fin D) : ℂ := if s i then -1 else 1
@[simp] lemma phase_conj (s : SignWord D) (i : Fin D) : conj (phase s i) = phase s i := by
  cases hi : s i <;> simp [phase,hi]
@[simp] lemma phase_sq (s : SignWord D) (i : Fin D) : phase s i * phase s i = 1 := by
  unfold phase; split <;> simp

def flip (i : Fin D) : Equiv.Perm (SignWord D) :=
  let f (s : SignWord D) (j : Fin D) := if i = j then !(s j) else s j
  have hf : Function.Involutive f := by
    intro s
    funext j
    by_cases h : i = j <;> simp [f,h]
  ⟨f,f,hf,hf⟩

lemma phase_average (i j : Fin D) :
    ∑ s : SignWord D, phase s i * phase s j =
      if i = j then (Fintype.card (SignWord D) : ℂ) else 0 := by
  by_cases h : i = j
  · simp [h]
  rw [if_neg h]
  have hf (s : SignWord D) : phase (flip i s) i * phase (flip i s) j =
      -(phase s i * phase s j) := by
    cases hi : s i <;> cases hj : s j <;> simp [phase, flip, hi, hj, h]
  have hs := Equiv.sum_comp (flip i) (fun s => phase s i * phase s j)
  simp only [hf, Finset.sum_neg_distrib] at hs
  exact neg_eq_self.mp hs

variable [NeZero D]
def twirl (A : Matrix (Fin a) (Fin D) ℂ) (t : Fin D) (s : SignWord D) :
    Matrix (Fin a) (Fin D) ℂ := fun x y => A x (y+t) * phase s y

lemma twirl_gram (A : Matrix (Fin a) (Fin D) ℂ) (t : Fin D) (s : SignWord D)
    (i j : Fin D) :
    ((twirl A t s)ᴴ * twirl A t s) i j =
      phase s i * phase s j * (Aᴴ * A) (i+t) (j+t) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, twirl,
    map_mul, phase_conj, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma twirl_isometry {A : Matrix (Fin a) (Fin D) ℂ} (h : Aᴴ * A = 1)
    (t : Fin D) (s : SignWord D) : (twirl A t s)ᴴ * twirl A t s = 1 := by
  ext i j
  rw [twirl_gram, h, Matrix.one_apply, Matrix.one_apply]
  by_cases he : i = j <;> simp [he]

lemma twirl_pair (A : Matrix (Fin a) (Fin D) ℂ) (B : Matrix (Fin b) (Fin D) ℂ)
    (t : Fin D) (s : SignWord D) :
    twirl A t s * (twirl B t s)ᵀ = A * Bᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, twirl]
  rw [← Equiv.sum_comp (Equiv.addRight t) (fun k => A i k * B j k)]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_mul_mul_comm, phase_sq, mul_one]
  rfl

lemma twirl_sum (A : Matrix (Fin a) (Fin D) ℂ) :
    (∑ t : Fin D, ∑ s : SignWord D, (twirl A t s)ᴴ * twirl A t s) =
      ((Fintype.card (SignWord D) : ℂ) * (Aᴴ * A).trace) • (1 : Matrix _ _ ℂ) := by
  ext i j
  simp only [Matrix.sum_apply, twirl_gram, ← Finset.sum_mul, phase_average,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    simp only [ite_true, mul_one, ← Finset.mul_sum]
    congr 1
    exact Equiv.sum_comp (Equiv.addLeft i) (fun k => (Aᴴ * A) k k)
  · simp [h]

lemma trace_gram_weight {m n : Type} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : (Aᴴ * A).trace = (matrixWeight A : ℂ) := by
  rw [Matrix.trace_mul_comm]
  simp [matrixWeight, Fintype.sum_prod_type, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.mul_conj]

lemma isometry_weight (A : Matrix (Fin a) (Fin D) ℂ) (B : Matrix (Fin b) (Fin D) ℂ)
    (hB : Bᴴ * B = 1) : matrixWeight (A * Bᵀ) = matrixWeight A := by
  have he : Bᵀ * (Bᵀ)ᴴ = 1 := by
    have ht := congrArg Matrix.transpose hB
    rw [show (Bᵀ)ᴴ = Bᴴᵀ from by ext; rfl]
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using ht
  apply Complex.ofReal_injective
  rw [← trace_gram_weight, ← trace_gram_weight, Matrix.trace_mul_comm,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ, he, Matrix.one_mul,
    Matrix.trace_mul_comm]

def scale (d : ℕ) : ℂ := 1 / (Real.sqrt d : ℂ)
@[simp] lemma scale_conj (d : ℕ) : conj (scale d) = scale d := by simp [scale]
lemma scale_square {d : ℕ} (hd : 0 < d) : scale d * scale d = (d : ℂ)⁻¹ := by
  have he : (Real.sqrt d : ℂ) ^ 2 = (d : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg d : (0:ℝ) ≤ d)
  rw [← pow_two, scale, div_pow, he, one_pow, one_div]

def aliceK (A : Matrix (Fin a) (Fin D) ℂ) (t : Fin D) (s : SignWord D) :=
  scale (Fintype.card (SignWord D)) • twirl A t s

lemma aliceK_sum (A : Matrix (Fin a) (Fin D) ℂ) :
    (∑ t : Fin D, ∑ s : SignWord D, (aliceK A t s)ᴴ * aliceK A t s) =
      (matrixWeight A : ℂ) • (1 : Matrix _ _ ℂ) := by
  have h : 0 < Fintype.card (SignWord D) := Fintype.card_pos
  have hne : (Fintype.card (SignWord D) : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  simp only [aliceK, Matrix.conjTranspose_smul, Complex.star_def, scale_conj, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, scale_square h, ← Finset.smul_sum, twirl_sum,
    trace_gram_weight, inv_mul_cancel_left₀ hne]

lemma outer_scale {m n : Type} (Z : Matrix m n ℂ) (c : ℂ) :
    outer (c • Z) = (c * conj c) • outer Z := by
  ext i j
  simp only [outer, Matrix.smul_apply, smul_eq_mul, map_mul]
  ring

lemma code_branch (A : Matrix (Fin a) (Fin D) ℂ) (B : Matrix (Fin b) (Fin D) ℂ)
    (t : Fin D) (s : SignWord D) :
    bobBranch (twirl B t s) (aliceBranch (aliceK A t s) (outer (mesCoeff D))) =
      ((Fintype.card (SignWord D) : ℂ)⁻¹ * (D : ℂ)⁻¹) • outer (A * Bᵀ) := by
  rw [alice_outer, bob_outer, aliceK]
  change outer (_ * (scale D • (1 : Matrix _ _ ℂ)) * _) = _
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul, twirl_pair,
    outer_scale, outer_scale, scale_conj, scale_conj, scale_square (NeZero.pos D),
    scale_square Fintype.card_pos, smul_smul, mul_comm]

lemma single_bob {c : ℕ} (K : Matrix (Fin c) (Fin b) ℂ)
    (h : Kᴴ * K = 1) (X : BipMatrix a b) : FiniteLOCC X (bobBranch K X) := by
  simpa only [Fin.sum_univ_one] using
    (FiniteLOCC.bob (fun _ : Fin 1 => K) (by simpa using h) X
      (fun _ => bobBranch K X) (fun _ => FiniteLOCC.identity _))

lemma alice_many {ι : Type} [Fintype ι] {c d f : ℕ}
    (K : ι → Matrix (Fin c) (Fin a) ℂ)
    (complete : ∑ i, (K i)ᴴ * K i = 1)
    (X : BipMatrix a b) (Y : ι → BipMatrix d f)
    (branches : ∀ i, FiniteLOCC (aliceBranch (K i) X) (Y i)) :
    FiniteLOCC X (∑ i, Y i) := by
  let e := (Fintype.equivFin ι).symm
  rw [← e.sum_comp Y]
  exact FiniteLOCC.alice (K ∘ e) ((e.sum_comp (fun i => (K i)ᴴ * K i)).trans complete)
    X (Y ∘ e) (fun i => branches (e i))

theorem prepare_factored {ι : Type} [Fintype ι]
    (A : ι → Matrix (Fin a) (Fin D) ℂ) (B : ι → Matrix (Fin b) (Fin D) ℂ)
    (hB : ∀ i, (B i)ᴴ * B i = 1) (hA : ∑ i, matrixWeight (A i) = 1) :
    FiniteLOCC (outer (mesCoeff D)) (∑ i, outer (A i * (B i)ᵀ)) := by
  let K := fun w : ι × Fin D × SignWord D => aliceK (A w.1) w.2.1 w.2.2
  let L := fun w : ι × Fin D × SignWord D => twirl (B w.1) w.2.1 w.2.2
  let X := outer (mesCoeff D)
  let Y := fun w => bobBranch (L w) (aliceBranch (K w) X)
  have hk : ∑ w, (K w)ᴴ * K w = 1 := by
    simp only [Fintype.sum_prod_type, K, aliceK_sum, ← Finset.sum_smul,
      ← Complex.ofReal_sum, hA, Complex.ofReal_one, one_smul]
  have hy : ∑ w, Y w = ∑ i, outer (A i * (B i)ᵀ) := by
    have hN : (Fintype.card (SignWord D) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    have hD : (D : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne D
    simp only [Fintype.sum_prod_type, Y, X, K, L, code_branch, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod,Nat.cast_mul,mul_assoc, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      mul_inv_cancel_left₀ hN, mul_inv_cancel₀ hD, one_smul]
  rw [← hy]
  exact alice_many K hk X Y (fun w => single_bob _ (twirl_isometry (hB w.1) _ _) _)

end EC2.Operational
