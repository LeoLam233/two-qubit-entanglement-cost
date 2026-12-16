import EC2.FFuchs

/-!
HHT's Bures distance has a different constant from the common convention
in FBures. We state its exact dimension-independent comparison (HHT (25))
using the unsquared root fidelity throughout.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Topology
open scoped Matrix
namespace EC2.Error

variable {d : Type} [Fintype d] [DecidableEq d]

def hhtBures (ρ σ : MState d) : ℝ := 2 * Real.sqrt (1 - rootFidelity ρ σ)

theorem rootFidelity_le_one (ρ σ : MState d) : rootFidelity ρ σ ≤ 1 := by
  have h := product_bound ρ.M.sqrt.mat σ.M.sqrt.mat
  rw [σ.M.sqrt.H.eq,mass_trace,mass_trace,Real.sqrt_one,one_mul] at h
  exact h

theorem hht_sq (ρ σ : MState d) :
    (hhtBures ρ σ)^2 = 4 * (1 - rootFidelity ρ σ) := by
  rw [hhtBures,mul_pow,Real.sq_sqrt (sub_nonneg.mpr (rootFidelity_le_one ρ σ))]
  ring

theorem hht25 (ρ σ : MState d) :
    (hhtBures ρ σ)^2 / 4 = 1 - rootFidelity ρ σ ∧
    1 - rootFidelity ρ σ ≤ TrDistance ρ σ ∧
    TrDistance ρ σ ≤ Real.sqrt (1 - rootFidelity ρ σ ^ 2) ∧
    Real.sqrt (1 - rootFidelity ρ σ ^ 2) =
      Real.sqrt ((hhtBures ρ σ)^2/2 - (hhtBures ρ σ)^4/16) := by
  refine ⟨by rw [hht_sq];ring,lower ρ σ,upper ρ σ,?_⟩
  rw [show (hhtBures ρ σ)^4 = ((hhtBures ρ σ)^2)^2 by ring, hht_sq]
  congr 1
  ring

theorem trDistance_le_hht (ρ σ : MState d) : TrDistance ρ σ ≤ hhtBures ρ σ := by
  refine (trDistance_le_bures _ _).trans ?_
  rw [bures,hhtBures,← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2),
    ← Real.sqrt_mul (sq_nonneg (2:ℝ))]
  apply Real.sqrt_le_sqrt
  rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith [rootFidelity_le_one ρ σ]

theorem hht_error_equivalence (a : ℕ → Type) [∀ n, Fintype (a n)] [∀ n, DecidableEq (a n)]
    (ρ σ : ∀ n, MState (a n)) :
    Tendsto (fun n => TrDistance (ρ n) (σ n)) atTop (𝓝 0) ↔
    Tendsto (fun n => hhtBures (ρ n) (σ n)) atTop (𝓝 0) := by
  constructor
  · intro ht
    have hlim : Tendsto (fun n => 2 * Real.sqrt (TrDistance (ρ n) (σ n))) atTop (𝓝 0) := by
      simpa using (ht.sqrt.const_mul 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => by unfold hhtBures;positivity)
      (fun n => mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (lower _ _)) (by norm_num))
  · intro ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => distance_nonneg _ _) (fun _ => trDistance_le_hht _ _)

theorem distance_triangle (ρ σ τ : MState d) :
    TrDistance ρ τ ≤ TrDistance ρ σ + TrDistance σ τ := by
  rw [TrDistance,TrDistance,TrDistance, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/2)
  simpa only [sub_add_sub_cancel] using Matrix.traceNorm_add_le (ρ.m-σ.m) (σ.m-τ.m)
end EC2.Error
