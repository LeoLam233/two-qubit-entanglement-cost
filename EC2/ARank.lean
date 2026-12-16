import EC2.ConsequencesLOCC
import EC2.ConvexRoofProduct

/-!
The finite-round converse uses the Schmidt number witness carried by every
leaf, even when its probability is zero. No selective protocol is substituted
for the tree in ConsequencesLOCC.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Matrix Kronecker

namespace EC2.Operational

def outer {a b : Type} (Z : Matrix a b ℂ) : Matrix (a × b) (a × b) ℂ :=
  fun x y => Z x.1 x.2 * conj (Z y.1 y.2)

theorem outer_mul {a b c d : Type} [Fintype a] [Fintype b]
    (L : Matrix c a ℂ) (Z : Matrix a b ℂ) (R : Matrix d b ℂ) :
    (L ⊗ₖ R) * outer Z * (L ⊗ₖ R)ᴴ = outer (L * Z * Rᵀ) := by
  let V (x : a × b) := Z x.1 x.2
  let T := L ⊗ₖ R
  let W (x : c × d) := (L * Z * Rᵀ) x.1 x.2
  have hw : T *ᵥ V = W := by
    funext ⟨x,y⟩
    simp only [T,V,W,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.mul_apply,
      Matrix.kroneckerMap_apply,Matrix.transpose_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  change T * Matrix.vecMulVec V (star V) * Tᴴ = Matrix.vecMulVec W (star W)
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,← Matrix.star_mulVec,hw]

theorem alice_outer {a b c : ℕ} (K : Matrix (Fin c) (Fin a) ℂ)
    (Z : Matrix (Fin a) (Fin b) ℂ) : aliceBranch K (outer Z) = outer (K * Z) := by
  rw [aliceBranch, outer_mul, Matrix.transpose_one, Matrix.mul_one]

theorem bob_outer {a b d : ℕ} (K : Matrix (Fin d) (Fin b) ℂ)
    (Z : Matrix (Fin a) (Fin b) ℂ) : bobBranch K (outer Z) = outer (Z * Kᵀ) := by
  rw [bobBranch, outer_mul, Matrix.one_mul]

def RankDecomp {a b : Type} [Fintype b] (D : ℕ) (Y : Matrix (a × b) (a × b) ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (W : ι → Matrix a b ℂ),
    (∀ i, (W i).rank ≤ D) ∧ Y = ∑ i, outer (W i)

theorem RankDecomp.single {a b : Type} [Fintype b] {D : ℕ} (Z : Matrix a b ℂ)
    (hz : Z.rank ≤ D) : RankDecomp D (outer Z) :=
  ⟨Unit, inferInstance, fun _ => Z, fun _ => hz, by simp⟩

theorem RankDecomp.sum {a b ι : Type} [Fintype ι] [Fintype b] {D : ℕ}
    {Y : ι → Matrix (a × b) (a × b) ℂ} (h : ∀ i, RankDecomp D (Y i)) :
    RankDecomp D (∑ i, Y i) := by
  classical
  unfold RankDecomp at h
  choose κ f W hW hY using h
  letI : ∀ i, Fintype (κ i) := f
  refine ⟨Σ i, κ i, inferInstance, fun i => W i.1 i.2, fun i => hW i.1 i.2, ?_⟩
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => hY i

theorem RankDecomp.relabel {a b c d : Type} [Fintype b] [Fintype d] {D : ℕ}
    {Y : Matrix (a × b) (a × b) ℂ} (h : RankDecomp D Y) (e : c ≃ a) (f : d ≃ b) :
    RankDecomp D (Y.submatrix (e.prodCongr f) (e.prodCongr f)) := by
  obtain ⟨ι, fi, W, hw, rfl⟩ := h
  refine ⟨ι, fi, fun i => (W i).submatrix e f, fun i => ?_, ?_⟩
  · rw [Matrix.rank_submatrix]
    exact hw i
  · ext x y
    simp [Matrix.sum_apply, outer]

theorem FiniteLOCC.rank_decomp {a b c d D : ℕ} {X : BipMatrix a b} {Y : BipMatrix c d}
    (h : FiniteLOCC X Y) :
    ∀ Z : Matrix (Fin a) (Fin b) ℂ, X = outer Z → Z.rank ≤ D → RankDecomp D Y := by
  induction h with
  | identity X =>
    rintro Z rfl hz
    exact RankDecomp.single Z hz
  | alice K complete X Y branches ih =>
    rintro Z rfl hz
    exact RankDecomp.sum fun i => ih i (K i * Z) (alice_outer _ _)
      ((Matrix.rank_mul_le_right _ _).trans hz)
  | bob K complete X Y branches ih =>
    rintro Z rfl hz
    exact RankDecomp.sum fun i => ih i (Z * (K i)ᵀ) (bob_outer _ _)
      ((Matrix.rank_mul_le_left _ _).trans hz)

theorem mes_grouped (a : Type) [Fintype a] [DecidableEq a] [Nonempty a] :
    partnerKet (Ket.MES Q) (Ket.MES a) = Ket.MES (Q × a) := by
  ext ⟨⟨i,j⟩,k,l⟩
  by_cases h : i = k <;> by_cases g : j = l <;>
    simp [partnerKet,Ket.relabel,Ket.prod,Ket.MES,Ket.apply,regroup,h,g,Fintype.card_prod,
      Real.sqrt_mul (Nat.cast_nonneg _),mul_comm]

theorem bell_tensor (n : ℕ) :
    qubitTensorPowerSucc bellPair n = MState.pure (Ket.MES (QCopies n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [qubitTensorPowerSucc, ih, bellPair, ← pure_partnerKet, mes_grouped]
    rfl

theorem bell_mes (k : ℕ) : bellPairs k = MState.pure (Ket.MES (Fin (2 ^ k))) := by
  cases k with
  | zero => rfl
  | succ n =>
    rw [bellPairs_succ, tensorTarget, bell_tensor, MState.relabel_pure]
    congr 1
    ext ⟨i,j⟩
    simp [Ket.relabel, Ket.MES, Ket.apply, qCopies_card]

def mesCoeff (d : ℕ) : Matrix (Fin d) (Fin d) ℂ := (1 / (Real.sqrt d : ℂ)) • (1 : Matrix _ _ ℂ)

theorem bell_outer (k : ℕ) : (bellPairs k).m = outer (mesCoeff (2 ^ k)) := by
  rw [bell_mes]
  ext ⟨i,j⟩ ⟨l,m⟩
  rw [MState.pure_apply]
  by_cases h : i = j <;> by_cases hl : l = m <;> simp [outer,mesCoeff,Matrix.one_apply,Ket.MES,Ket.apply,h,hl]

theorem FiniteLOCC.bell_rank {k c d : ℕ} {Y : BipMatrix c d}
    (h : FiniteLOCC (bellPairs k).m Y) : RankDecomp (2 ^ k) Y :=
  h.rank_decomp _ (bell_outer _) (by simpa using (mesCoeff (2 ^ k)).rank_le_card_width)

end EC2.Operational
