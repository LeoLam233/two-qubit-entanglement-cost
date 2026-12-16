import EC2.ADistance
import EC2.ARankEntropy
import EC2.Wootters
import EC2.ConsequencesOperational

/-!
Converse for the exact operational definition. The continuity modulus is
used only on one copy. This avoids any extra asymptotic-continuity premise.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Topology
open scoped ENNReal
namespace EC2.Operational

theorem tensor_lower_near (hstrong : TensorPowerStrong)
    (ρ : MState (Q × Q)) {r δ : ℝ}
    (hδ : ∀ σ : MState (Q × Q), TrDistance σ ρ < δ → r ≤ formationBits σ)
    (n : ℕ) (Ω : MState (QCopies n × QCopies n))
    (h : TrDistance Ω (qubitTensorPowerSucc ρ n) < δ) :
    ((n+1 : ℕ) : ℝ) * r ≤ formationBits Ω := by
  induction n with
  | zero =>
    rw [zero_add, Nat.cast_one, one_mul]
    exact hδ Ω h
  | succ n ih =>
    change TrDistance Ω (partnerProduct ρ (qubitTensorPowerSucc ρ n)) < δ at h
    have ha := (trDistance_AB _ _).trans_lt h
    have hb := (trDistance_aux _ _).trans_lt h
    rw [marginalAB_partnerProduct] at ha
    rw [marginalAux_partnerProduct] at hb
    apply LE.le.trans _ (hstrong n Ω)
    convert add_le_add (hδ _ ha) (ih _ hb) using 1
    push_cast
    ring

/-- A single error threshold works for every block length and every
complete adaptive protocol. This also controls subsequence formulations. -/
theorem uniform_converse (hstrong : TensorPowerStrong)
    (ρ : MState (Q × Q)) {r : ℝ} (hr : r < formationBits ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n k : ℕ) (Y : MState (Fin (2^(n+1)) × Fin (2^(n+1)))),
      FiniteLOCC (bellPairs k).m Y.m → TrDistance Y (tensorTarget ρ n) < δ →
      r ≤ (k:ℝ)/((n+1:ℕ):ℝ) := by
  obtain ⟨δ,hδ,hu⟩ := trDistance_open_lower continuous_formation_twoQubit ρ hr
  refine ⟨δ,hδ,?_⟩
  intro n k Y hY hn
  let e := tensorBasisEquiv n
  let Ω := Y.relabel (e.prodCongr e)
  have heq : (tensorTarget ρ n).relabel (e.prodCongr e) = qubitTensorPowerSucc ρ n := by
    apply MState.ext_m
    ext i j
    rcases i with ⟨i,i2⟩; rcases j with ⟨j,j2⟩;simp [tensorTarget, MState.relabel_m, e]
  have ht := trDistance_relabel_le Y (tensorTarget ρ n) (e.prodCongr e)
  rw [heq] at ht
  have hl := tensor_lower_near hstrong ρ hu n Ω (ht.trans_lt hn)
  have hd : RankDecomp (2 ^ k) Ω.m := hY.bell_rank.relabel e e
  have hu' := hd.formation (ρ := Ω) (by positivity)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_div_cancel_right₀ _
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'] at hu'
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact hl.trans hu'

theorem achievable_ge_formation (hstrong : TensorPowerStrong)
    {ρ : MState (Q × Q)} {R : ℝ} (hR : AchievableDilutionRate ρ R) :
    formationBits ρ ≤ R := by
  obtain ⟨_, k, Y, hY, he, hr⟩ := hR
  apply le_of_forall_lt_imp_le_of_dense
  intro r hr'
  obtain ⟨δ,hδ,hu⟩ := uniform_converse hstrong ρ hr'
  apply ge_of_tendsto hr
  filter_upwards [he.eventually (gt_mem_nhds hδ)] with n hn
  exact hu n (k n) (Y n) (hY n) hn

theorem cost_ge_formation (hstrong : TensorPowerStrong) (ρ : MState (Q × Q)) :
    ENNReal.ofReal (formationBits ρ) ≤ entanglementCost ρ := by
  apply le_sInf
  rintro _ ⟨R, hR, rfl⟩
  exact ENNReal.ofReal_le_ofReal (achievable_ge_formation hstrong hR)

end EC2.Operational
