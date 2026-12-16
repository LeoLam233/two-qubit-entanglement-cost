import EC2.ClosedCore
import EC2.ACost

/-! # Operational closure -/
noncomputable section
namespace EC2.Closed
theorem operational_regularization : Operational.HHTRegularization :=
  Operational.regularization_of_strong tensorPowerStrong

/-- Equation (4), defined as an infimum of achievable operational rates. -/
theorem entanglement_cost_formula (ρ : MState (Q × Q)) :
    Operational.entanglementCost ρ = ENNReal.ofReal (Entropy.wBits (concurrence ρ)) := by
  rw [Operational.cost_of_strong tensorPowerStrong,wootters_formation ρ]

theorem entanglement_cost_finite (ρ : MState (Q × Q)) :
    Operational.entanglementCost ρ ≠ ⊤ := by
  rw [entanglement_cost_formula]; exact ENNReal.ofReal_ne_top

theorem entanglement_cost_real_formula (ρ : MState (Q × Q)) :
    (Operational.entanglementCost ρ).toReal = Entropy.wBits (concurrence ρ) := by
  rw [Operational.cost_of_strong tensorPowerStrong, ENNReal.toReal_ofReal (formationBits_nonneg ρ),
    wootters_formation ρ]

end EC2.Closed
