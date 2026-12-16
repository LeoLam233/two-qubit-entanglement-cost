import EC2.WEqualize
import EC2.Literature
import EC2.ConcurrenceFull

/-!
# Both Wootters formulas, with no published-result premise
-/
noncomputable section
open scoped Matrix ComplexConjugate
namespace EC2
open ConcurrenceReduction Wootters

theorem wootters_spectral : WoottersSpectralFormula := by
  intro ρ
  refine le_antisymm ?_ (spectral_le_concurrence ρ)
  obtain ⟨e,he,hc⟩ := common_ensemble ρ
  have h : concurrence ρ ≤ (Ensemble.pure_average_NNReal
      (phaseConcurrence ∘ KetUpToPhase.mk) e : ℝ) := by
    rw [← he]; exact convex_roof_le_any_ensemble phaseConcurrence e
  rw [pure_average_real] at h
  refine h.trans_eq ?_
  calc
    _ = ∑ i, (e.distr i : ℝ) * spectralConcurrence (qubitHermitian ρ) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hz : (e.distr i : ℝ) = 0
      · rw [hz, zero_mul, zero_mul]
      · rw [phaseConcurrence_mk, hc i hz]
    _ = _ := by rw [← Finset.sum_mul, e.distr.normalized, one_mul]

theorem optimal_common_concurrence (ρ : MState (Q × Q)) :
    ∃ e : PEnsemble (Q × Q) (Fin 4), Ensemble.mix (Ensemble.toMEnsemble e) = ρ ∧
      ∀ i, (e.distr i : ℝ) ≠ 0 → (pureConcurrence (e.states i) : ℝ) = concurrence ρ := by
  rw [wootters_spectral ρ]
  exact common_ensemble ρ

theorem wootters_formation : Literature.WoottersFormation := by
  intro ρ
  obtain ⟨e,he,hc⟩ := optimal_common_concurrence ρ
  exact formation_of_common ρ e he hc

/-- Manuscript Lemma 2, Eq. (13). This entry point is independent of
the block bound and of operational coding. -/
theorem fixed_axis_concurrence_closed (ρ : MState (Q × Q))
    (n m : ConcurrenceGeometry.Vec3) (hn : IsMarginalAxis (marginalBlochA ρ) n)
    (hm : IsMarginalAxis (marginalBlochB ρ) m) :
    concurrence ρ ≤ transverseBound ρ n m :=
  fixed_axis_concurrence wootters_spectral ρ n m hn hm

theorem continuous_formation_twoQubit :
    Continuous (formationBits (a := Q) (b := Q)) := by
  rw [funext wootters_formation]
  have hc := concurrence_continuous wootters_spectral
  unfold Entropy.wBits Entropy.wNats
  fun_prop

end EC2
