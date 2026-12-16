import EC2.HMoments
import EC2.HScalar

/-!
Integrate the supporting inequality against a single positive measure.
The moments for the four axes are related by measure-preserving linear
changes of coordinates.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set Topology Matrix
open scoped Matrix
namespace EC2.Hanner

variable {n : Type} [Fintype n] [DecidableEq n] {A B C D : Mat n} {q : ℝ}

lemma fst_nonzero : ∀ᵐ p ∂twoD, p.1 ≠ 0 :=
  Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0:ℝ))
lemma snd_nonzero : ∀ᵐ p ∂twoD, p.2 ≠ 0 :=
  Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume (0:ℝ))

lemma moment_change (g : ℝ × ℝ → ℝ × ℝ) (hg : MeasurePreserving g twoD twoD)
    (hp : ∀ᵐ p ∂twoD, plane C D (g p) = plane A B p)
    {m : ℝ} (hh : Moment C D q Prod.fst m) :
    Moment A B q (fun p => (g p).1) m := by
  have he : weighted A B q (fun p => (g p).1) =ᵐ[twoD] weighted C D q Prod.fst ∘ g := by
    filter_upwards [hp] with p h
    simp only [weighted,Function.comp_apply,h]
  refine ⟨(hg.integrable_comp_of_integrable hh.1).congr he.symm,?_⟩
  have hi := hh.1.aestronglyMeasurable
  have hi' : AEStronglyMeasurable (weighted C D q Prod.fst) (twoD.map g) := hg.map_eq.symm ▸ hi
  rw [integral_congr_ae he, Function.comp_def, ← integral_map hg.measurable.aemeasurable hi',
    hg.map_eq,hh.2]

variable [Nonempty n]

lemma moment_snd (h : Regular A B) (hq : 2 ≤ q) : Moment A B q Prod.snd (power h.2.1 q) := by
  refine moment_change Prod.swap Measure.measurePreserving_swap ?_ (moment_fst h.swap hq)
  filter_upwards [fst_nonzero,snd_nonzero] with p hp hp'
  exact plane_swap h hp hp'

lemma moment_add (h : Regular A B) (hq : 2 ≤ q) :
    Moment A B q (fun p => p.1+p.2) (power (h.1.add h.2.1) q) := by
  have hh : Regular (A+B) B := by simpa using h.shear 1
  have hg : MeasurePreserving (fun p : ℝ × ℝ => (p.1+p.2,p.2)) twoD twoD :=
    measurePreserving_add_prod volume volume
  refine moment_change _ hg ?_ (moment_fst hh hq)
  filter_upwards [fst_nonzero,hg.quasiMeasurePreserving.ae fst_nonzero] with p hp hp'
  simpa using plane_shear h 1 hp (y := p.2) (by simpa using hp')

lemma moment_sub (h : Regular A B) (hq : 2 ≤ q) :
    Moment A B q (fun p => p.1-p.2) (power (h.1.sub h.2.1) q) := by
  have hh : Regular (A-B) B := by simpa [sub_eq_add_neg] using h.shear (-1)
  have hg : MeasurePreserving (fun p : ℝ × ℝ => (p.1-p.2,p.2)) twoD twoD :=
    measurePreserving_sub_prod volume volume
  refine moment_change _ hg ?_ (moment_fst hh hq)
  filter_upwards [fst_nonzero,hg.quasiMeasurePreserving.ae fst_nonzero] with p hp hp'
  simpa [sub_eq_add_neg] using plane_shear h (-1) hp (y := p.2)
    (by simpa [sub_eq_add_neg] using hp')

def magnitude (h : A.IsHermitian) (q : ℝ) := power h q ^ (1/q)

lemma magnitude_pow (h : A.IsHermitian) (hq : 2 ≤ q) : magnitude h q ^ q = power h q := by
  have hn : 0 ≤ power h q := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  rw [magnitude, ← Real.rpow_mul hn,one_div_mul_cancel (by linarith : q ≠ 0),Real.rpow_one]

theorem regular_hanner (h : Regular A B) (hq : 2 ≤ q) :
    power (h.1.add h.2.1) q + power (h.1.sub h.2.1) q ≤
      (magnitude h.1 q + magnitude h.2.1 q)^q + |magnitude h.1 q - magnitude h.2.1 q|^q := by
  obtain ⟨u,v,_,_,he,hs⟩ := supporting_form hq
    (show 0 < magnitude h.1 q from Real.rpow_pos_of_pos (power_pos h.1 h.left _) _)
    (show 0 < magnitude h.2.1 q from Real.rpow_pos_of_pos (power_pos h.2.1 h.right _) _)
  rw [← he, magnitude_pow _ hq,magnitude_pow _ hq]
  obtain ⟨hp,ep⟩ := moment_add h hq
  obtain ⟨hm,em⟩ := moment_sub h hq
  obtain ⟨hx,ex⟩ := moment_fst h hq
  obtain ⟨hy,ey⟩ := moment_snd h hq
  have hl := integral_mono (hp.add hm) ((hx.const_mul u).add (hy.const_mul v)) (by
    intro p
    simp only [Pi.add_apply,weighted]
    have hv := mul_le_mul_of_nonneg_right (hs p.1 p.2) (plane_nonneg h p)
    simpa only [scalar,add_mul,mul_assoc] using hv)
  simp only [Pi.add_apply] at hl
  rw [integral_add hp hm,integral_add (hx.const_mul u) (hy.const_mul v),
    integral_const_mul, integral_const_mul, ep,em,ex,ey] at hl
  apply le_of_mul_le_mul_left _ (normalization_pos hq)
  linarith

end EC2.Hanner
