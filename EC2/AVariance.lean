import EC2.ATruncate

/-!
Elementary finite coding estimate. The variance here includes the variation
of the entropy across the pure-ensemble labels, not just the variation
conditional on a label. In particular no equal-entanglement decomposition
is needed for the direct part.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Finset
namespace EC2.Operational

variable {a b ι κ : Type} [Fintype a] [Fintype b] [Fintype ι] [Fintype κ]
    [DecidableEq a] [DecidableEq b]

def devSq (p : ProbDistribution a) (c : ℝ) :=
  ∑ i, (p i : ℝ) * (-Real.log (p i : ℝ) - c)^2

lemma devSq_nonneg (p : ProbDistribution a) (c : ℝ) : 0 ≤ devSq p c :=
  sum_nonneg fun i _ => mul_nonneg (p i).zero_le_coe (sq_nonneg _)

lemma spectrum_center (ρ : MState a) (c : ℝ) :
    (∑ i, (ρ.spectrum i : ℝ) * (-Real.log (ρ.spectrum i : ℝ) - c)) =
      Sᵥₙ ρ - c := by
  change _ = (∑ i, Real.negMulLog (ρ.spectrum i : ℝ)) - c
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, ρ.spectrum.normalized, one_mul,
    Real.negMulLog_def, mul_neg, neg_mul]

lemma devSq_prod (ρ : MState a) (σ : MState b) (c d : ℝ) :
    devSq (ρ.prod σ).spectrum (c+d) =
      devSq ρ.spectrum c + devSq σ.spectrum d + 2 * (Sᵥₙ ρ - c) * (Sᵥₙ σ - d) := by
  obtain ⟨e,he⟩ := MState.spectrum_prod ρ σ
  let p (i : a) := (ρ.spectrum i : ℝ)
  let q (j : b) := (σ.spectrum j : ℝ)
  let x (i : a) := -Real.log (p i) - c
  let y (j : b) := -Real.log (q j) - d
  have hh (i : a) (j : b) :
      (p i * q j) * (-Real.log (p i * q j) - (c+d))^2 =
        (p i * x i^2) * q j + p i * (q j * y j^2) + 2 * (p i * x i) * (q j * y j) := by
    by_cases hp : p i = 0
    · simp [hp]
    by_cases hq : q j = 0
    · simp [hq]
    rw [Real.log_mul hp hq]
    unfold x y
    ring
  have hp : ∑ i, p i = 1 := ρ.spectrum.normalized
  have hq : ∑ j, q j = 1 := σ.spectrum.normalized
  rw [devSq, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [he, Prob.coe_mul]
  change (∑ i, ∑ j, (p i * q j) * (-Real.log (p i * q j) - (c+d))^2) = _
  simp only [hh, sum_add_distrib, ← mul_sum, ← sum_mul, hp,hq,mul_one,one_mul]
  rw [← spectrum_center ρ, ← spectrum_center σ]
  rfl

def averageNats (e : PEnsemble (a × b) ι) :=
  ∑ i, (e.distr i : ℝ) * Sᵥₙ (MState.pure (e.states i)).traceRight

def dispersion (e : PEnsemble (a × b) ι) (c : ℝ) :=
  ∑ i, (e.distr i : ℝ) * devSq (MState.pure (e.states i)).traceRight.spectrum c

def errorMass (e : PEnsemble (a × b) ι) (D : ℕ) :=
  ∑ i, (e.distr i : ℝ) * discarded D (MState.pure (e.states i)).traceRight.spectrum

lemma dispersion_nonneg (e : PEnsemble (a × b) ι) (c : ℝ) : 0 ≤ dispersion e c :=
  sum_nonneg fun i _ => mul_nonneg (e.distr i).zero_le_coe (devSq_nonneg _ _)

lemma errorMass_nonneg (e : PEnsemble (a × b) ι) (D : ℕ) : 0 ≤ errorMass e D :=
  sum_nonneg fun i _ => mul_nonneg (e.distr i).zero_le_coe (discarded_nonneg _ _)

lemma averageNats_eq (e : PEnsemble (a × b) ι) :
    averageNats e = (∑ i, (e.distr i : ℝ) *
      entropyBits (MState.pure (e.states i)).traceRight) * Real.log 2 := by
  have hl := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  simp only [averageNats, entropyBits, sum_mul, mul_assoc, div_mul_cancel₀ _ hl]

variable [Nonempty a] [Nonempty b]

lemma dispersion_partner (e : PEnsemble (Q × Q) ι) (f : PEnsemble (a × b) κ) (d : ℝ) :
    dispersion (partnerEnsemble e f) (averageNats e + d) =
      dispersion e (averageNats e) + dispersion f d := by
  let p (i : ι) := (e.distr i : ℝ)
  let q (j : κ) := (f.distr j : ℝ)
  let X i := (MState.pure (e.states i)).traceRight
  let Y j := (MState.pure (f.states j)).traceRight
  let c := averageNats e
  have hp : ∑ i, p i = 1 := e.distr.normalized
  have hq : ∑ j, q j = 1 := f.distr.normalized
  have hx : ∑ i, p i * (Sᵥₙ (X i) - c) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp,one_mul]
    exact sub_self _
  rw [dispersion, Fintype.sum_prod_type]
  change (∑ i, ∑ j, (p i * q j) * devSq (MState.pure
    (partnerKet (e.states i) (f.states j))).traceRight.spectrum (c+d)) = _
  simp only [pure_partnerKet, partnerProduct_traceRight, devSq_prod]
  have he (i : ι) (j : κ) : (p i * q j) * (devSq (X i).spectrum c +
      devSq (Y j).spectrum d + 2 * (Sᵥₙ (X i) - c) * (Sᵥₙ (Y j) - d)) =
      p i * devSq (X i).spectrum c * q j + p i * (q j * devSq (Y j).spectrum d) +
      2 * (p i * (Sᵥₙ (X i) - c)) * (q j * (Sᵥₙ (Y j) - d)) := by ring
  change (∑ i, ∑ j, (p i * q j) * (devSq (X i).spectrum c +
      devSq (Y j).spectrum d + 2 * (Sᵥₙ (X i) - c) * (Sᵥₙ (Y j) - d))) = _
  simp only [he, sum_add_distrib, ← mul_sum, ← sum_mul, hp, hq, hx,
    mul_zero,zero_mul,add_zero,mul_one,one_mul]
  rfl

theorem tensor_dispersion (ρ : MState (Q × Q)) (e : PEnsemble (Q × Q) ι)
    (he : Ensemble.mix (Ensemble.toMEnsemble e) = ρ) (n : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (f : PEnsemble (QCopies n × QCopies n) κ),
      Ensemble.mix (Ensemble.toMEnsemble f) = qubitTensorPowerSucc ρ n ∧
      dispersion f (((n+1:ℕ):ℝ) * averageNats e) =
        ((n+1:ℕ):ℝ) * dispersion e (averageNats e) := by
  induction n with
  | zero =>
    refine ⟨ι, inferInstance, e, he, ?_⟩
    simp
  | succ n ih =>
    obtain ⟨κ,fk,f,hf,hv⟩ := ih
    refine ⟨ι × κ, inferInstance, partnerEnsemble e f,?_,?_⟩
    · rw [partnerEnsemble_mix, he, hf]
      rfl
    · rw [show ((n.succ+1:ℕ):ℝ) = 1 + ((n+1:ℕ):ℝ) by push_cast; ring,
        add_mul, one_mul, dispersion_partner, hv, add_mul, one_mul]

lemma cutoff_variance (p : ProbDistribution a) (k : ℕ) (c t : ℝ)
    (ht : 0 ≤ t) (hk : c + t ≤ (k:ℝ) * Real.log 2) :
    discarded (2^k) p * t^2 ≤ devSq p c := by
  rw [discarded, sum_mul]
  apply sum_le_sum
  intro i _
  have hp := (p i).zero_le_coe
  split
  next h =>
    rcases hp.eq_or_lt with he|hi
    · simp [← he]
    have hw := Real.log_le_log (mul_pos (by positivity) hi) h.le
    rw [Real.log_mul (by positivity) hi.ne', Nat.cast_pow, Nat.cast_ofNat,
      Real.log_pow, Real.log_one] at hw
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht (by linarith) _) hi.le
  next h => exact (zero_mul _).le.trans (mul_nonneg hp (sq_nonneg _))

lemma errorMass_variance (e : PEnsemble (a × b) ι) (k : ℕ) (c t : ℝ)
    (ht : 0 ≤ t) (hk : c + t ≤ (k:ℝ) * Real.log 2) :
    errorMass e (2^k) * t^2 ≤ dispersion e c := by
  rw [errorMass, sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (cutoff_variance _ _ _ _ ht hk) (e.distr i).zero_le_coe

end EC2.Operational
