import EC2.HRegular
import EC2.ConcurrenceContinuity
import EC2.EntropyMatrixAlgebra

/-!
Remove regularity with a doubled pencil. Each individual nonzero real
combination has an explicit inverse off the limiting parameter. Passage
to the limit uses continuous functional calculus on Hermitian matrices.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set Topology Matrix
open scoped Matrix ComplexConjugate
namespace EC2.Hanner

variable {n : Type} [Fintype n] [DecidableEq n]

lemma corner_unit (A : Mat n) (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
    IsUnit (fromBlocks A (z • 1) (w • 1) (0 : Mat n)) := by
  let T : Mat (n ⊕ n) := fromBlocks 0 (w⁻¹ • (1 : Mat n))
    (z⁻¹ • (1 : Mat n)) (-(z⁻¹ • (w⁻¹ • A)))
  have he : fromBlocks A (z • 1) (w • 1) (0 : Mat n) * T = 1 := by
    simp only [T, fromBlocks_multiply,Matrix.mul_zero,zero_add,Matrix.zero_mul,add_zero,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,mul_neg,
      smul_neg,smul_zero,inv_smul_smul₀ hz,inv_smul_smul₀ hw,add_neg_cancel,fromBlocks_one]
    rw [smul_comm w⁻¹ z,inv_smul_smul₀ hz,add_neg_cancel,neg_zero,add_zero,fromBlocks_one]
  exact ⟨⟨_,T,he,(mul_eq_one_comm).mp he⟩,rfl⟩

def embed (A : HermitianMat n ℂ) : HermitianMat (n ⊕ n) ℂ :=
  ⟨fromBlocks A.mat 0 0 0,A.H.fromBlocks (by simp) Matrix.isHermitian_zero⟩

def cross (n : Type) [Fintype n] [DecidableEq n] (z : ℂ) : HermitianMat (n ⊕ n) ℂ :=
  ⟨fromBlocks 0 (z • (1 : Mat n)) (conj z • (1 : Mat n)) 0,
    Matrix.isHermitian_zero.fromBlocks (by simp [Complex.star_def]) Matrix.isHermitian_zero⟩

def perturb (A : HermitianMat n ℂ) (z : ℂ) (t : ℝ) := embed A + t • cross n z

@[fun_prop] lemma perturb_cont (A : HermitianMat n ℂ) (z : ℂ) :
    Continuous (perturb A z) := by unfold perturb;fun_prop

@[simp] lemma perturb_zero (A : HermitianMat n ℂ) (z : ℂ) :
    perturb A z 0 = embed A := by simp [perturb]

lemma real_scale (a : ℝ) (z : ℂ) : a • (z • (1 : Mat n)) = ((a:ℂ)*z) • (1 : Mat n) := by
  ext i j
  simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul,mul_assoc]

lemma perturb_entries (A : HermitianMat n ℂ) (z : ℂ) (t : ℝ) :
    (perturb A z t).mat =
      fromBlocks A.mat (((t:ℂ)*z) • 1) (((t:ℂ)*conj z) • 1) (0 : Mat n) := by
  change fromBlocks A.mat 0 0 0 + t • fromBlocks 0 (z • (1 : Mat n)) (conj z • (1 : Mat n)) 0 = _
  simp [fromBlocks_smul,fromBlocks_add,real_scale]

lemma perturb_regular (A B : HermitianMat n ℂ) {t : ℝ} (ht : t ≠ 0) :
    Regular (perturb A 1 t).mat (perturb B Complex.I t).mat := by
  refine ⟨(perturb A 1 t).H,(perturb B Complex.I t).H,?_⟩
  intro x y h
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  have hz : (x:ℂ)+y*Complex.I ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    simp at hr hi
    exact h.elim (fun hx => hx hr) (fun hy => hy hi)
  have hw : (x:ℂ)+y*conj Complex.I ≠ 0 := by
    intro he
    apply hz
    simpa using congrArg (starRingEnd ℂ) he
  simp only [perturb_entries,fromBlocks_smul,fromBlocks_add,real_scale,← add_smul,
    smul_zero,add_zero,map_one,mul_one]
  apply corner_unit
  · convert mul_ne_zero ht' hz using 1
    ring
  · convert mul_ne_zero ht' hw using 1
    ring

def stat (q : ℝ) (A : HermitianMat n ℂ) := power A.H q
def mag (q : ℝ) (A : HermitianMat n ℂ) := (stat q A)^(1/q)

variable {q : ℝ}

lemma stat_trace (q : ℝ) (A : HermitianMat n ℂ) :
    stat q A = (A.cfc (fun x => |x|^q)).trace := (A.trace_cfc_eq (fun x => |x|^q)).symm

lemma stat_nonneg (q : ℝ) (A : HermitianMat n ℂ) : 0 ≤ stat q A :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _

lemma stat_cont (hq : 2 ≤ q) :
    Continuous (stat q (n := n)) := by
  rw [funext (stat_trace q)]
  have hq' : 0 ≤ q := by linarith
  exact ConcurrenceReduction.continuous_hermitian_trace.comp
    (HermitianMat.cfc_continuous (f := fun x => |x|^q) (by fun_prop))

lemma mag_cont (hq : 2 ≤ q) :
    Continuous (mag q (n := n)) := by
  have hp : 0 ≤ 1/q := div_nonneg zero_le_one (by linarith)
  exact (stat_cont hq).rpow_const (fun _ => Or.inr hp)

lemma stat_embed (hq : 2 ≤ q) (A : HermitianMat n ℂ) : stat q (embed A) = stat q A := by
  have hz : ∑ i, |(Matrix.isHermitian_zero (n := n) (α := ℂ)).eigenvalues i|^q = 0 := by
    rw [Entropy.sum_function_eigenvalues_eq_roots _ _ (fun x => |x|^q),
      Matrix.charpoly_zero,Polynomial.roots_X_pow]
    suffices h : ∀ m : ℕ, (Multiset.map (fun x : ℂ => |x.re|^q) (m • {0} : Multiset ℂ)).sum = 0 from h _
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [succ_nsmul,Multiset.map_add,Multiset.sum_add,ih];simp [Real.zero_rpow (by linarith : q ≠ 0)]
  unfold stat power
  rw [Entropy.sum_function_eigenvalues_fromBlocks A.mat (0:Mat n) A.H
    Matrix.isHermitian_zero (embed A).H (fun x => |x|^q),hz,add_zero]

lemma mag_embed (hq : 2 ≤ q) (A : HermitianMat n ℂ) : mag q (embed A) = mag q A := by
  rw [mag,mag,stat_embed hq]

lemma embed_add (A B : HermitianMat n ℂ) : embed A + embed B = embed (A+B) := by
  ext1
  simp [embed,fromBlocks_add]

lemma embed_sub (A B : HermitianMat n ℂ) : embed A - embed B = embed (A-B) := by
  ext1
  simp [embed,sub_eq_add_neg,fromBlocks_neg,fromBlocks_add]

theorem hermitian_hanner [Nonempty n] (A B : HermitianMat n ℂ) (hq : 2 ≤ q) :
    stat q (A+B) + stat q (A-B) ≤ (mag q A + mag q B)^q + |mag q A - mag q B|^q := by
  let X := perturb A 1
  let Y := perturb B Complex.I
  let L (t : ℝ) := stat q (X t + Y t) + stat q (X t - Y t)
  let R (t : ℝ) := (mag q (X t) + mag q (Y t))^q + |mag q (X t) - mag q (Y t)|^q
  have hx : Continuous X := perturb_cont _ _
  have hy : Continuous Y := perturb_cont _ _
  have hl : Continuous L := ((stat_cont hq).comp (hx.add hy)).add ((stat_cont hq).comp (hx.sub hy))
  have hc := (mag_cont hq).comp hx
  have hd := (mag_cont hq).comp hy
  have hp : 0 ≤ q := by linarith
  have hr : Continuous R := ((hc.add hd).rpow_const (fun _ => Or.inr hp)).add
    ((hc.sub hd).abs.rpow_const (fun _ => Or.inr hp))
  have h : L 0 ≤ R 0 := by
    apply le_of_tendsto_of_tendsto (hl.continuousWithinAt (x := 0) (s := {0}ᶜ))
      (hr.continuousWithinAt (x := 0) (s := {0}ᶜ))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact regular_hanner (perturb_regular A B ht) hq
  simpa only [L,R,X,Y,perturb_zero,embed_add,embed_sub,stat_embed hq,mag_embed hq] using h

end EC2.Hanner
