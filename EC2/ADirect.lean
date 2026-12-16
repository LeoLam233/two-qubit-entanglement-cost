import EC2.AVariance
import EC2.AFactor

/-!
One-shot dilution and achievability. The actual tensor basis equivalence is
used on both sides. The protocol consumes an integer number of Bell pairs
for every positive block length; the rounding overhead vanishes.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Topology
open scoped ENNReal
namespace EC2.Operational

theorem one_shot {ι : Type} [Fintype ι] (ρ : MState (Q × Q))
    (n k : ℕ) (hk : k ≤ n + 1) (e : PEnsemble (QCopies n × QCopies n) ι)
    (he : Ensemble.mix (Ensemble.toMEnsemble e) = qubitTensorPowerSucc ρ n) :
    ∃ Y : MState (Fin (2^(n+1)) × Fin (2^(n+1))),
      FiniteLOCC (bellPairs k).m Y.m ∧
      TrDistance Y (tensorTarget ρ n) ≤ Real.sqrt (2 * errorMass e (2^k)) := by
  let D := 2^k
  choose φ hφ hdist using fun i => truncate (e.states i) (D := D) (by unfold D; positivity)
  let g : PEnsemble (QCopies n × QCopies n) ι := ⟨φ,e.distr⟩
  let σ := Ensemble.mix (Ensemble.toMEnsemble g)
  let f := (tensorBasisEquiv n).symm
  refine ⟨σ.relabel (f.prodCongr f), ?_, ?_⟩
  · exact prepare_rank _ (Nat.pow_le_pow_right (by decide) hk)
      ((ensemble_rank g hφ).relabel f f)
  · apply (trDistance_relabel_le σ (qubitTensorPowerSucc ρ n) _).trans
    rw [← he]
    apply (distance_mixture_le e.distr φ e.states).trans
    exact (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hdist i)
      (e.distr i).zero_le_coe)).trans (average_sqrt _ _ (fun _ => discarded_nonneg _ _))

theorem achievable_one (ρ : MState (Q × Q)) : AchievableDilutionRate ρ 1 := by
  refine ⟨zero_le_one, fun n => n+1, tensorTarget ρ, fun n => ?_, ?_, ?_⟩
  · have h := exists_pure_ensemble_formationBits_lt (tensorTarget ρ n) zero_lt_one
    obtain ⟨m,hm,e,he,_⟩ := h
    apply prepare_rank _ le_rfl
    rw [← he]
    exact ensemble_rank e (fun i => Matrix.rank_le_width _)
  · have h (n : ℕ) : TrDistance (tensorTarget ρ n) (tensorTarget ρ n) = 0 := trDistance_eq_zero.mpr rfl
    simp only [h]
    exact tendsto_const_nhds
  · have h (n : ℕ) : ((n+1:ℕ):ℝ) / ((n+1:ℕ):ℝ) = 1 := div_self (by positivity)
    simp only [h]
    exact tendsto_const_nhds

lemma ceil_rate_tendsto (R : ℝ) (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ => ((⌈R * ((n+1:ℕ):ℝ)⌉₊:ℕ):ℝ) / ((n+1:ℕ):ℝ)) atTop (𝓝 R) := by
  have hl : Tendsto (fun n : ℕ => R + 1 / ((n+1:ℕ):ℝ)) atTop (𝓝 R) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp
      (tendsto_add_atTop_nat 1)).const_add R
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl ?_ ?_
  · intro n
    exact (le_div_iff₀ (by positivity)).mpr (Nat.le_ceil _)
  · intro n
    rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ R * ((n+1:ℕ):ℝ))).le

lemma direct_error {N V d W : ℝ} (hN : 0 < N) (hd : 0 < d)
    (h : W * (N*d)^2 ≤ N * V) :
    2 * W ≤ (2 * V / d^2) / N := by
  rw [le_div_iff₀ hN, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hN
  convert mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2) using 1 <;> ring

theorem achievable_above (ρ : MState (Q × Q)) {R : ℝ}
    (hr : formationBits ρ < R) (hr' : R ≤ 1) :
    AchievableDilutionRate ρ R := by
  have hR : 0 ≤ R := (formationBits_nonneg ρ).trans hr.le
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨m,hm,e,he,hc⟩ := exists_pure_ensemble_formationBits_lt ρ (sub_pos.mpr hr)
  let c := averageNats e
  let V := dispersion e c
  let d := R * Real.log 2 - c
  have hd : 0 < d := by
    unfold d c
    rw [averageNats_eq]
    exact sub_pos.mpr (mul_lt_mul_of_pos_right (by linarith) hl)
  let k (n : ℕ) := ⌈R * ((n+1:ℕ):ℝ)⌉₊
  have hs (n : ℕ) : ∃ Y : MState (Fin (2^(n+1)) × Fin (2^(n+1))),
      FiniteLOCC (bellPairs (k n)).m Y.m ∧
      TrDistance Y (tensorTarget ρ n) ≤ Real.sqrt ((2 * V / d^2) / ((n+1:ℕ):ℝ)) := by
    let N := ((n+1:ℕ):ℝ)
    have hn : 0 < N := by unfold N; positivity
    have hk : k n ≤ n + 1 := Nat.ceil_le.mpr (mul_le_of_le_one_left hn.le hr')
    have hk' : N * c + N * d ≤ (k n : ℝ) * Real.log 2 := by
      have hrn : R * N ≤ (k n : ℝ) := Nat.le_ceil _
      unfold d
      convert mul_le_mul_of_nonneg_right hrn hl.le using 1
      ring
    obtain ⟨κ,fκ,f,hf,hv⟩ := tensor_dispersion ρ e he n
    obtain ⟨Y,hy,hY⟩ := one_shot ρ n (k n) hk f hf
    have ht := errorMass_variance f (k n) _ _ (mul_pos hn hd).le hk'
    refine ⟨Y,hy,hY.trans (Real.sqrt_le_sqrt (direct_error hn hd ?_))⟩
    exact ht.trans_eq hv
  choose Y hY hdist using hs
  refine ⟨hR,k,Y,hY,?_,ceil_rate_tendsto R hR⟩
  have hlim := ((tendsto_const_div_atTop_nhds_zero_nat (2 * V / d^2)).comp
    (tendsto_add_atTop_nat 1)).sqrt
  rw [Real.sqrt_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => distance_nonneg _ _) hdist

theorem cost_le_formation (ρ : MState (Q × Q)) :
    entanglementCost ρ ≤ ENNReal.ofReal (formationBits ρ) := by
  apply ge_of_tendsto (ENNReal.tendsto_ofReal
    (show Tendsto id (𝓝[>] (formationBits ρ)) (𝓝 (formationBits ρ)) from nhdsWithin_le_nhds))
  filter_upwards [self_mem_nhdsWithin] with R (hR : formationBits ρ < R)
  rcases le_total R 1 with h|h
  · exact entanglementCost_le_of_achievable _ (achievable_above ρ hR h)
  · exact (entanglementCost_le_of_achievable _ (achievable_one ρ)).trans
      (ENNReal.ofReal_le_ofReal h)

end EC2.Operational
