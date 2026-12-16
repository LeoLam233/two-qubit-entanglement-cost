import EC2.Targets
import EC2.WOrdered
import EC2.BlockGeneral
import EC2.HRect

/-!
# Paper endpoints without any literature interfaces

The earlier conditional statements retain their names. The dependencies of the
non-operational declarations are proved here. The operational closure is in EC2.Closed. These public entry
points are stated directly on the physical objects.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Topology

namespace EC2.Closed

section Blocks
variable {r s : Type} [Fintype r] [Fintype s] [DecidableEq r] [DecidableEq s]

/-- Lemma 1, equation (5). -/
theorem balanced_block_entropy
    (M : Matrix (Q × r) (Q × s) ℂ) (x y : ℝ)
    (hM : matrixWeight M = 1)
    (h00 : matrixWeight (matrixBlock M 0 0) = x / 2)
    (h01 : matrixWeight (matrixBlock M 0 1) = y / 2)
    (h10 : matrixWeight (matrixBlock M 1 0) = y / 2)
    (h11 : matrixWeight (matrixBlock M 1 1) = x / 2)
    (hxy : x+y = 1) :
    Entropy.wBits |x-y| +
      (∑ i : Q, ∑ j : Q, weightedBlockEntropy (matrixBlock M i j)) ≤
        entropyBits (gramState M hM) :=
  balanced_complex_rectangular_block_entropy M x y hM h00 h01 h10 h11 hxy
    (complex_rectangular_hanner _ _)

/-- Equation (12), with no balance hypothesis. -/
theorem general_block_entropy
    (M : Matrix (Q × r) (Q × s) ℂ) (hM : matrixWeight M = 1) :
    Entropy.wBits |diagonalMass M - offDiagonalMass M| +
      (∑ i : Q, ∑ j : Q, weightedBlockEntropy (matrixBlock M i j)) +
      fourOutcomeBits M - Real.binEntropy (diagonalMass M) / Real.log 2 - 1 ≤
        entropyBits (gramState M hM) :=
  general_block_entropy_of_hanner M hM (complex_rectangular_hanner _ _)

end Blocks

/-- Lemma 2, equation (13). -/
theorem fixed_axis_concurrence (ρ : MState (Q × Q))
    (n m : ConcurrenceGeometry.Vec3)
    (hn : IsMarginalAxis (marginalBlochA ρ) n)
    (hm : IsMarginalAxis (marginalBlochB ρ) m) :
    concurrence ρ ≤ transverseBound ρ n m :=
  fixed_axis_concurrence_closed ρ n m hn hm

section Auxiliary
variable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
  [Nonempty a] [Nonempty b]

/-- Equation (25). -/
theorem pure_entropy (ψ : Ket ((Q × a) × (Q × b))) :
    formationBits (marginalAB (MState.pure ψ)) +
      formationBits (marginalAux (MState.pure ψ)) ≤
        entropyBits (MState.pure ψ).traceRight :=
  pure_entropy_from_fixed_axis fixed_axis_concurrence wootters_formation
    (complex_rectangular_hanner _ _) ψ

/-- Equation (1). -/
theorem strong_superadditivity (Ω : MState ((Q × a) × (Q × b))) :
    formationBits (marginalAB Ω) + formationBits (marginalAux Ω) ≤ formationBits Ω :=
  EC2.strong_superadditivity (complex_rectangular_hanner _ _) wootters_formation wootters_spectral Ω

/-- Equation (2). -/
theorem arbitrary_partner_additivity (ρ : MState (Q × Q)) (σ : MState (a × b)) :
    formationBits (partnerProduct ρ σ) = formationBits ρ + formationBits σ :=
  formationBits_partner_additivity_of_strong strong_superadditivity ρ σ

end Auxiliary

theorem tensorPowerStrong : TensorPowerStrong := fun _ Ω => strong_superadditivity Ω

/-- Equation (3), all n positive. -/
theorem formation_tensor_power (ρ : MState (Q × Q)) (n : ℕ) (hn : 0 < n) :
    formationBits (qubitTensorPower ρ n hn) = (n : ℝ) * Entropy.wBits (concurrence ρ) := by
  rw [formationBits_tensorPower_of_strong tensorPowerStrong,wootters_formation ρ]

theorem regularized_limit (ρ : MState (Q × Q)) :
    Tendsto (fun n : ℕ => formationBits (qubitTensorPowerSucc ρ n) / ((n+1:ℕ):ℝ))
      atTop (𝓝 (formationBits ρ)) :=
  formationBits_tensorPower_limit tensorPowerStrong ρ

end EC2.Closed
