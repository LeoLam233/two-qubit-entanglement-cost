import EC2.Closed

/-! The infimal rate is attained by a genuine all-block-length sequence,
not just limits of unrelated asymptotic costs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Topology
namespace EC2.Operational

abbrev Output (n : ℕ) := MState (Fin (2^(n+1)) × Fin (2^(n+1)))

def goodBlock (ρ : MState (Q × Q)) (n : ℕ) (η : ℝ) : Prop :=
  ∃ (k : ℕ) (Y : Output n), FiniteLOCC (bellPairs k).m Y.m ∧
    TrDistance Y (tensorTarget ρ n) < η ∧ |(k:ℝ)/((n+1:ℕ):ℝ) - formationBits ρ| < η

theorem eventually_good (ρ : MState (Q × Q)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, goodBlock ρ n η := by
  obtain ⟨R,hR,hu⟩ : ∃ R : ℝ, AchievableDilutionRate ρ R ∧ R ≤ formationBits ρ + η/2 := by
    rcases le_total 1 (formationBits ρ + η/2) with h|h
    · exact ⟨1,achievable_one ρ,h⟩
    · exact ⟨_,achievable_above ρ (by linarith : formationBits ρ < formationBits ρ + η/2) h,le_rfl⟩
  have hl := achievable_ge_formation Closed.tensorPowerStrong hR
  obtain ⟨_,k,Y,hy,he,hr⟩ := hR
  filter_upwards [he.eventually (gt_mem_nhds hη),
    (Metric.tendsto_nhds.mp hr) (η/2) (by positivity)] with n h1 h2
  rw [Real.dist_eq,abs_lt] at h2
  exact ⟨k n,Y n,hy n,h1,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

theorem achievable_formation (ρ : MState (Q × Q)) :
    AchievableDilutionRate ρ (formationBits ρ) := by
  classical
  let t (j : ℕ) : ℝ := 1 / ((j+1:ℕ):ℝ)
  have ht : Tendsto t atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 1)
  let P (n j : ℕ) := goodBlock ρ n (t j)
  have hp (j : ℕ) : ∀ᶠ n in atTop, P n j := eventually_good ρ (by unfold t;positivity)
  let f (n : ℕ) := Nat.findGreatest (P n) n
  have hf : Tendsto f atTop atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [eventually_ge_atTop j,hp j] with n hn hg
    exact Nat.le_findGreatest (P := P n) hn hg
  have hc (n : ℕ) : ∃ (k : ℕ) (Y : Output n), FiniteLOCC (bellPairs k).m Y.m ∧
      (P n 0 → TrDistance Y (tensorTarget ρ n) < t (f n) ∧
        |(k:ℝ)/((n+1:ℕ):ℝ) - formationBits ρ| < t (f n)) := by
    by_cases hn : P n 0
    · obtain ⟨k,Y,hy,h⟩ := (Nat.findGreatest_spec (P := P n) (Nat.zero_le n) hn :
        goodBlock ρ n (t (f n)))
      exact ⟨k,Y,hy,fun _ => h⟩
    obtain ⟨_,k,Y,hy,_⟩ := achievable_one ρ
    exact ⟨k n,Y n,hy n,fun h => (hn h).elim⟩
  choose k Y hy h using hc
  have hl := ht.comp hf
  refine ⟨formationBits_nonneg ρ,k,Y,hy,?_,?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hp 0,hl.eventually (gt_mem_nhds he)] with n hn ht'
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (distance_nonneg _ _)]
    exact ((h n hn).1).trans ht'
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hp 0,hl.eventually (gt_mem_nhds he)] with n hn ht'
    rw [Real.dist_eq]
    exact ((h n hn).2).trans ht'

theorem optimal_rate (ρ : MState (Q × Q)) :
    IsLeast {R : ℝ | AchievableDilutionRate ρ R} (Entropy.wBits (concurrence ρ)) := by
  rw [← wootters_formation]
  exact ⟨achievable_formation ρ, fun _ h => achievable_ge_formation Closed.tensorPowerStrong h⟩

end EC2.Operational
