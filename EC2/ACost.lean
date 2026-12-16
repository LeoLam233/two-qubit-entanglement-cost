import EC2.AConverse
import EC2.ADirect

/-!
Operational result proved directly at the scope required. First derive
operational cost from strong superadditivity, then identify the regularized
limit. There is no general HHT input or dimension-dependent continuity input.
-/
noncomputable section
open Filter Topology
namespace EC2.Operational

theorem cost_of_strong (hs : TensorPowerStrong) (ρ : MState (Q × Q)) :
    entanglementCost ρ = ENNReal.ofReal (formationBits ρ) :=
  le_antisymm (cost_le_formation ρ) (cost_ge_formation hs ρ)

theorem regularization_of_strong (hs : TensorPowerStrong) : HHTRegularization := by
  intro ρ c hc
  have he : c = formationBits ρ := tendsto_nhds_unique hc (formationBits_tensorPower_limit hs ρ)
  rw [he]
  exact cost_of_strong hs ρ

end EC2.Operational
