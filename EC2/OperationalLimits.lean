import EC2.Rate
import EC2.HHMetric

/-!
A robustness check for the operational endpoint. Even if, separately
at each block length, the class of outputs is enlarged to all trace-distance
limits of finite adaptive LOCC outputs, the cost cannot decrease.
Also verify the two-tolerance, single-block convention using the exact
Bures normalization in HHT, with the same ordinary Bell resource as EC2.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Topology
namespace EC2.Operational
open EC2.Error

def reachable {n : ℕ} (k : ℕ) (Y : Output n) :=
  FiniteLOCC (bellPairs k).m Y.m

def reachableLimit {n : ℕ} (k : ℕ) (Y : Output n) :=
  ∀ ε : ℝ, 0 < ε → ∃ Z : Output n, reachable k Z ∧ TrDistance Z Y < ε

theorem reachable.limit {n k : ℕ} {Y : Output n} (h : reachable k Y) :
    reachableLimit k Y := by
  intro ε hε
  exact ⟨Y,h,(trDistance_eq_zero.mpr rfl).trans_lt hε⟩

def limitRate (ρ : MState (Q × Q)) (R : ℝ) :=
  0 ≤ R ∧ ∃ (k : ℕ → ℕ) (Y : ∀ n, Output n), (∀ n, reachableLimit (k n) (Y n)) ∧
    Tendsto (fun n => TrDistance (Y n) (tensorTarget ρ n)) atTop (𝓝 0) ∧
    Tendsto (fun n => (k n:ℝ)/((n+1:ℕ):ℝ)) atTop (𝓝 R)

theorem limitRate_iff (ρ : MState (Q × Q)) (R : ℝ) :
    limitRate ρ R ↔ AchievableDilutionRate ρ R := by
  constructor
  · rintro ⟨h,k,Y,hY,he,hr⟩
    choose Z hZ ht using fun n => hY n (1/((n+1:ℕ):ℝ)) (by positivity)
    refine ⟨h,k,Z,hZ,?_,hr⟩
    have h0 : Tendsto (fun n : ℕ => 1/((n+1:ℕ):ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 1)
    have hl := h0.add he
    rw [zero_add] at hl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun n => distance_nonneg _ _)
      (fun n => (distance_triangle _ (Y n) _).trans (add_le_add_left (ht n).le _))
  · rintro ⟨h,k,Y,hY,he,hr⟩
    exact ⟨h,k,Y,fun n => reachable.limit (hY n),he,hr⟩

theorem limitRate_least (ρ : MState (Q × Q)) :
    IsLeast {R : ℝ | limitRate ρ R} (Entropy.wBits (concurrence ρ)) := by
  simp only [limitRate_iff]
  exact optimal_rate ρ

def twoTolerance (ρ : MState (Q × Q)) (R : ℝ) : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ (n k : ℕ) (Y : Output n),
    reachable k Y ∧ |R - (k:ℝ)/((n+1:ℕ):ℝ)| ≤ δ ∧ hhtBures Y (tensorTarget ρ n) ≤ ε

def twoToleranceLimit (ρ : MState (Q × Q)) (R : ℝ) : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ (n k : ℕ) (Y : Output n),
    reachableLimit k Y ∧ |R - (k:ℝ)/((n+1:ℕ):ℝ)| ≤ δ ∧ hhtBures Y (tensorTarget ρ n) ≤ ε

theorem twoTolerance.limit {ρ : MState (Q × Q)} {R : ℝ} (h : twoTolerance ρ R) :
    twoToleranceLimit ρ R := by
  intro ε δ hε hδ
  obtain ⟨n,k,Y,hy,hr,ht⟩ := h ε δ hε hδ
  exact ⟨n,k,Y,hy.limit,hr,ht⟩

/-- Only a single successful block is required at each pair of tolerances.
There is no lower bound on its length. -/
theorem twoTolerance_converse {ρ : MState (Q × Q)} {R : ℝ}
    (h : twoToleranceLimit ρ R) : formationBits ρ ≤ R := by
  by_contra! hr
  obtain ⟨r,hr₁,hr₂⟩ := exists_between hr
  obtain ⟨η,hη,hu⟩ := uniform_converse Closed.tensorPowerStrong ρ hr₂
  obtain ⟨n,k,Y,hy,hr',he⟩ := h (η/2) ((r-R)/2) (by positivity) (by linarith)
  obtain ⟨Z,hz,hzy⟩ := hy (η/2) (by positivity)
  have he' := (trDistance_le_hht Y (tensorTarget ρ n)).trans he
  have hl := hu n k Z hz ((distance_triangle _ Y _).trans_lt (by linarith))
  linarith [(abs_le.mp hr').1]

theorem twoTolerance_direct (ρ : MState (Q × Q)) :
    twoTolerance ρ (formationBits ρ) := by
  obtain ⟨_,k,Y,hY,he,hr⟩ := achievable_formation ρ
  have hb := (hht_error_equivalence _ Y (tensorTarget ρ)).mp he
  intro ε δ hε hδ
  obtain ⟨n,hn,hn'⟩ := (Eventually.and (hb.eventually (gt_mem_nhds hε))
    ((Metric.tendsto_nhds.mp hr) δ hδ)).exists
  rw [Real.dist_eq,abs_sub_comm] at hn'
  exact ⟨n,k n,Y n,hY n,hn'.le,hn.le⟩

theorem twoTolerance_least (ρ : MState (Q × Q)) :
    IsLeast {R : ℝ | twoTolerance ρ R} (Entropy.wBits (concurrence ρ)) ∧
    IsLeast {R : ℝ | twoToleranceLimit ρ R} (Entropy.wBits (concurrence ρ)) := by
  rw [← wootters_formation]
  have h := twoTolerance_direct ρ
  exact ⟨⟨h,fun _ hx => twoTolerance_converse (twoTolerance.limit hx)⟩,
    ⟨h.limit,fun _ hx => twoTolerance_converse hx⟩⟩

end EC2.Operational
