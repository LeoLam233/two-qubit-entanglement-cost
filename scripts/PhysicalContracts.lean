import EC2

/-!
These are type ascriptions, not new mathematical declarations. Each asks Lean
to use exactly one already compiled theorem at a handwritten target type.
There are no section variables, assumed facts, tactics or proof adapters.
Expanded forms make the indexing, units, convex-roof and operational
conventions reviewable independently of short API names.
-/
set_option pp.fullNames true
set_option format.width 144
set_option maxHeartbeats 150000
open Filter Topology EC2 EC2.Operational EC2.ConcurrenceGeometry
open scoped Matrix ComplexConjugate ComplexOrder

-- (1): arbitrary mixed state, independent ancilla dimensions, ordinary partial traces.
#check (@EC2.Closed.strong_superadditivity :
  ∀ {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    [Nonempty a] [Nonempty b] (Ω : MState ((Fin 2 × a) × (Fin 2 × b))),
    (EoF (Ω.relabel (regroup a b)).traceRight : ℝ) / Real.log 2 +
      (EoF (Ω.relabel (regroup a b)).traceLeft : ℝ) / Real.log 2 ≤
      (EoF Ω : ℝ) / Real.log 2)

-- (2): equality for product with a general bipartite partner.
#check (@EC2.Closed.arbitrary_partner_additivity :
  ∀ {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    [Nonempty a] [Nonempty b] (ρ : MState (Fin 2 × Fin 2)) (σ : MState (a × b)),
    (EoF ((ρ.prod σ).relabel (regroup a b).symm) : ℝ) / Real.log 2 =
      (EoF ρ : ℝ) / Real.log 2 + (EoF σ : ℝ) / Real.log 2)

-- (3): every n > 0, not just a limit.
#check (@EC2.Closed.formation_tensor_power :
  ∀ (ρ : MState (Fin 2 × Fin 2)) (n : ℕ), 0 < n →
    (EoF (qubitTensorPowerSucc ρ (n - 1)) : ℝ) / Real.log 2 =
    (n : ℝ) * (Real.binEntropy
      ((1 + Real.sqrt (1 - (convex_roof phaseConcurrence ρ : ℝ) ^ 2)) / 2) / Real.log 2))

-- (4): extended-real infimum of actual rates, Bell pairs and no postselection,
-- trace distance = one half trace norm, all block lengths starting at one.
#check (@EC2.Closed.entanglement_cost_formula :
  ∀ (ρ : MState (Fin 2 × Fin 2)),
    sInf (ENNReal.ofReal '' {R : ℝ | 0 ≤ R ∧
      ∃ (k : ℕ → ℕ) (Y : (n : ℕ) → MState (Fin (2 ^ (n + 1)) × Fin (2 ^ (n + 1)))),
        (∀ n, FiniteLOCC (bellPairs (k n)).m (Y n).m) ∧
        Tendsto (fun n : ℕ => (1 / 2 : ℝ) *
          ((Y n).m - ((qubitTensorPowerSucc ρ n).relabel
            ((tensorBasisEquiv n).symm.prodCongr (tensorBasisEquiv n).symm)).m).traceNorm)
          atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ => (k n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 R)}) =
      ENNReal.ofReal (Real.binEntropy
        ((1 + Real.sqrt (1 - (convex_roof phaseConcurrence ρ : ℝ) ^ 2)) / 2) / Real.log 2))

-- (5): normalized complex matrix with balanced block probabilities, including zeros.
#check (@EC2.Closed.balanced_block_entropy :
  ∀ {r s : Type} [Fintype r] [Fintype s] [DecidableEq r] [DecidableEq s]
    (M : Matrix (Fin 2 × r) (Fin 2 × s) ℂ) (x y : ℝ)
    (hM : ∑ p : (Fin 2 × r) × (Fin 2 × s), Complex.normSq (M p.1 p.2) = 1),
    (∑ p : r × s, Complex.normSq (M (0,p.1) (0,p.2))) = x / 2 →
    (∑ p : r × s, Complex.normSq (M (0,p.1) (1,p.2))) = y / 2 →
    (∑ p : r × s, Complex.normSq (M (1,p.1) (0,p.2))) = y / 2 →
    (∑ p : r × s, Complex.normSq (M (1,p.1) (1,p.2))) = x / 2 →
    x + y = 1 →
      Real.binEntropy ((1 + Real.sqrt (1 - |x-y| ^ 2)) / 2) / Real.log 2 +
      (∑ i : Fin 2, ∑ j : Fin 2, weightedBlockEntropy
        (fun a : r => fun b : s => M (i,a) (j,b))) ≤
        Sᵥₙ (MState.pure (ketOfMatrix M hM)).traceRight / Real.log 2)

-- (6): rectangular Schatten q norms through the Gram spectrum, arbitrary real q >= 2.
#check (@EC2.Closed.hanner :
  ∀ {r s : Type} [Fintype r] [Fintype s] [DecidableEq r] [DecidableEq s]
    (X Y : Matrix r s ℂ) (q : ℝ), 2 ≤ q →
    let N := fun M : Matrix r s ℂ =>
      (∑ i, ((Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues i) ^ (q/2)) ^ (1/q)
    N (X + Y) ^ q + N (X - Y) ^ q ≤ (N X + N Y) ^ q + |N X - N Y| ^ q)

-- (12): unrestricted correction, normalized input only.
#check (@EC2.Closed.general_block_entropy :
  ∀ {r s : Type} [Fintype r] [Fintype s] [DecidableEq r] [DecidableEq s]
    (M : Matrix (Fin 2 × r) (Fin 2 × s) ℂ) (hM : matrixWeight M = 1),
    let p := fun (i j : Fin 2) => ∑ z : r × s, Complex.normSq (M (i,z.1) (j,z.2))
    let x := p 0 0 + p 1 1
    let y := p 0 1 + p 1 0
    Real.binEntropy ((1 + Real.sqrt (1 - |x-y| ^ 2)) / 2) / Real.log 2 +
      (∑ i : Fin 2, ∑ j : Fin 2, weightedBlockEntropy (matrixBlock M i j)) +
      (∑ i : Fin 2, ∑ j : Fin 2, Real.negMulLog (p i j)) / Real.log 2 -
      Real.binEntropy x / Real.log 2 - 1 ≤
      Sᵥₙ (MState.pure (ketOfMatrix M hM)).traceRight / Real.log 2)

-- (13): every allowed pair of axes, arbitrary at zero Bloch vector.
#check (@EC2.Closed.fixed_axis_concurrence :
  ∀ (ρ : MState (Fin 2 × Fin 2)) (n m : Fin 3 → ℝ),
    (dot3 n n = 1 ∧ ∃ α : ℝ, marginalBlochA ρ = fun i => α * n i) →
    (dot3 m m = 1 ∧ ∃ β : ℝ, marginalBlochB ρ = fun i => β * m i) →
    (convex_roof phaseConcurrence ρ : ℝ) ≤
      sSup {z : ℝ | ∃ u v : Fin 3 → ℝ, dot3 u u = 1 ∧ dot3 v v = 1 ∧
        dot3 n u = 0 ∧ dot3 m v = 0 ∧
        z = |dot3 u ((correlationMatrix ρ).mulVec v)|})

-- (25): every pure extension, the same bipartition and no entropy-unit change.
#check (@EC2.Closed.pure_entropy :
  ∀ {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    [Nonempty a] [Nonempty b] (ψ : Ket ((Fin 2 × a) × (Fin 2 × b))),
    (EoF ((MState.pure ψ).relabel (regroup a b)).traceRight : ℝ) / Real.log 2 +
      (EoF ((MState.pure ψ).relabel (regroup a b)).traceLeft : ℝ) / Real.log 2 ≤
      Sᵥₙ (MState.pure ψ).traceRight / Real.log 2)

-- Wootters: characteristic polynomial with multiplicities and entrywise conjugation.
#check (@EC2.ordered_wootters :
  ∀ (ρ : MState (Fin 2 × Fin 2)),
    let J : Matrix (Fin 4) (Fin 4) ℂ := !![0,0,0,-1; 0,0,1,0; 0,1,0,0; -1,0,0,0]
    let A := twoQubitMatrix ρ
    ∃ d : Fin 4 → ℝ, (∀ i, 0 ≤ d i) ∧ Antitone d ∧
      (A * (J * A.map (starRingEnd ℂ) * J)).charpoly =
        ∏ i, (Polynomial.X - Polynomial.C ((d i : ℂ)^2)) ∧
      (convex_roof phaseConcurrence ρ : ℝ) = max 0 (d 0 - d 1 - d 2 - d 3) ∧
      (EoF ρ : ℝ) / Real.log 2 = Real.binEntropy
        ((1 + Real.sqrt (1 - (max 0 (d 0 - d 1 - d 2 - d 3)) ^ 2)) / 2) / Real.log 2)

-- Physical definitions: full matrix domain, von Neumann entropy in bits,
-- all finite pure-state ensembles and the pure concurrence normalization.
#check (@EC2.Closed.density_iff :
  ∀ {d : Type} [Fintype d] [DecidableEq d] (X : Matrix d d ℂ),
    (∃ ρ : MState d, ρ.m = X) ↔ X.PosSemidef ∧ X.trace = 1)

#check (@EC2.Closed.von_neumann_bits :
  ∀ {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d),
    Sᵥₙ ρ / Real.log 2 = (∑ i, Real.negMulLog (ρ.M.H.eigenvalues i)) / Real.log 2)

#check (@EC2.Closed.formation_inf :
  ∀ {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    [Nonempty a] [Nonempty b] (ρ : MState (a × b)),
    IsGLB {x : ℝ | ∃ (ι : Type) (_ : Fintype ι) (e : PEnsemble (a × b) ι),
      Ensemble.mix (Ensemble.toMEnsemble e) = ρ ∧
      x = ∑ i, (e.distr i : ℝ) * (Sᵥₙ (MState.pure (e.states i)).traceRight / Real.log 2)}
      ((EoF ρ : ℝ) / Real.log 2))

#check (@EC2.concurrence_pure :
  ∀ ψ : Ket (Fin 2 × Fin 2), (convex_roof phaseConcurrence (MState.pure ψ) : ℝ) =
    2 * ‖ψ (0,0) * ψ (1,1) - ψ (0,1) * ψ (1,0)‖)

-- Explicit matrix-element order and sum convention.
#check (@EC2.Closed.physical_AB :
  ∀ {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (Ω : MState ((Fin 2 × a) × (Fin 2 × b))) (i j : Fin 2 × Fin 2),
    (Ω.relabel (regroup a b)).traceRight.m i j =
      ∑ p : a × b, Ω.m ((i.1,p.1),(i.2,p.2)) ((j.1,p.1),(j.2,p.2)))

#check (@EC2.Closed.physical_aux :
  ∀ {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (Ω : MState ((Fin 2 × a) × (Fin 2 × b))) (i j : a × b),
    (Ω.relabel (regroup a b)).traceLeft.m i j =
      ∑ p : Fin 2 × Fin 2, Ω.m ((p.1,i.1),(p.2,i.2)) ((p.1,j.1),(p.2,j.2)))

#check (@EC2.Closed.physical_product :
  ∀ {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (ρ : MState (Fin 2 × Fin 2)) (σ : MState (a × b)) (i j : (Fin 2 × a) × (Fin 2 × b)),
    ((ρ.prod σ).relabel (regroup a b).symm).m i j =
      ρ.m (i.1.1,i.2.1) (j.1.1,j.2.1) * σ.m (i.1.2,i.2.2) (j.1.2,j.2.2))

#check (@EC2.gramState_matrix :
  ∀ {r s : Type} [Fintype r] [Fintype s] [DecidableEq r] [DecidableEq s]
    (Z : Matrix r s ℂ) (h : (∑ p : r × s, Complex.normSq (Z p.1 p.2)) = 1),
    (MState.pure (ketOfMatrix Z h)).traceRight.m = Z * Zᴴ)

-- Actual entanglement resource, complete protocols and error conventions.
#check (@EC2.Operational.bell_mes :
  ∀ k : ℕ, bellPairs k = MState.pure (Ket.MES (Fin (2 ^ k))))

#check (@EC2.Operational.FiniteLOCC.preserves_trace :
  ∀ {a b c d : ℕ} {X : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ}
    {Y : Matrix (Fin c × Fin d) (Fin c × Fin d) ℂ},
    FiniteLOCC X Y → Y.trace = X.trace)

#check (@EC2.Operational.FiniteLOCC.preserves_posSemidef :
  ∀ {a b c d : ℕ} {X : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ}
    {Y : Matrix (Fin c × Fin d) (Fin c × Fin d) ℂ},
    FiniteLOCC X Y → X.PosSemidef → Y.PosSemidef)

#check (@EC2.Error.lower :
  ∀ {d : Type} [Fintype d] [DecidableEq d] (ρ σ : MState d),
    1 - (ρ.M.sqrt.mat * σ.M.sqrt.mat).traceNorm ≤ (1 / 2 : ℝ) * (ρ.m - σ.m).traceNorm)

#check (@EC2.Error.upper :
  ∀ {d : Type} [Fintype d] [DecidableEq d] (ρ σ : MState d),
    (1 / 2 : ℝ) * (ρ.m - σ.m).traceNorm ≤ Real.sqrt (1 - (ρ.M.sqrt.mat * σ.M.sqrt.mat).traceNorm ^ 2))

#check (@EC2.Error.hht_error_equivalence :
  ∀ (a : ℕ → Type) [∀ n, Fintype (a n)] [∀ n, DecidableEq (a n)]
    (ρ σ : (n : ℕ) → MState (a n)),
    Tendsto (fun n => (1 / 2 : ℝ) * ((ρ n).m - (σ n).m).traceNorm) atTop (𝓝 0) ↔
    Tendsto (fun n => 2 * Real.sqrt
      (1 - ((ρ n).M.sqrt.mat * (σ n).M.sqrt.mat).traceNorm)) atTop (𝓝 0))

-- The two-qubit regularization statement appears as a result, not as input.
#check (@EC2.Closed.operational_regularization :
  ∀ (ρ : MState (Fin 2 × Fin 2)) (c : ℝ),
    Tendsto (fun n : ℕ =>
      ((EoF (qubitTensorPowerSucc ρ n) : ℝ) / Real.log 2) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 c) →
    sInf (ENNReal.ofReal '' {R : ℝ | AchievableDilutionRate ρ R}) = ENNReal.ofReal c)
