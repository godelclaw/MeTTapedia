import Mettapedia.Combinatorics.WitnessRigidity.KernelLiftRecovery

/-!
# A sharp multiplier certificate with prescribed observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.KernelLift
open Finset JointTest LinearBudget
open scoped Classical

variable {I J X Y : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]

noncomputable section

variable {A : I → X → ℝ} {d : I → ℝ} {a f p : X → ℝ}

def Slice (A : I → X → ℝ) (d : I → ℝ) (p : X → ℝ) :=
  Law p ∧ ∀ i, mean p (A i) = d i

def center (A : I → X → ℝ) (d : I → ℝ) (i : I) := fun x => A i x - d i

def Accepts (A : I → X → ℝ) (d : I → ℝ) (a f : X → ℝ) :=
  ∀ ⦃p⦄, Slice A d p → mean p a ≤ 0 → mean p f ≤ 0

def Bound (A : I → X → ℝ) (d : I → ℝ) (a f : X → ℝ) (c : ℝ) :=
  ∃ u : I → ℝ, 0 ≤ c ∧ ∀ x, f x ≤ c*a x + charge univ u (center A d) x

omit [Fintype I] in
theorem Slice.zero (h : Slice A d p) (i : I) : mean p (center A d i) = 0 := by
  change mean p (A i - fun _ => d i) = 0
  rw [mean_sub,h.2,mean_const h.1,sub_self]

theorem Slice.charge_zero (h : Slice A d p) (u : I → ℝ) :
    mean p (charge univ u (center A d)) = 0 := by
  rw [mean_charge]
  simp [h.zero]

theorem Bound.estimate {c : ℝ} (h : Bound A d a f c) (hp : Slice A d p) :
    mean p f ≤ c * mean p a := by
  obtain ⟨u,_,hu⟩ := h
  have he : mean p f ≤ mean p (c • a + charge univ u (center A d)) := mean_mono hp.1.nn hu
  rwa [mean_add,mean_scale,hp.charge_zero,add_zero] at he

theorem certificate : Accepts A d a f ↔ ∃ c, Bound A d a f c := by
  rw [show (∃ c, Bound A d a f c) ↔ Implication (center A d) a f from implication_iff.symm]
  constructor
  · intro h p hp he ha
    let m := ∑ x, p x
    rcases (sum_nonneg (s := univ) (f := p) (fun x _ => hp x)).eq_or_lt with hz|hz
    · have h₀ : p = 0 := ThreePoint.zero_law hp (by simpa [mean] using hz.ge)
      simp [h₀,mean]
    have hm : 0 < m := hz
    let q := m⁻¹ • p
    have hq : Law q := by
      refine ⟨fun x => mul_nonneg (inv_nonneg.mpr hm.le) (hp x),?_⟩
      simp only [q,Pi.smul_apply,smul_eq_mul,← mul_sum]
      exact inv_mul_cancel₀ hm.ne'
    have hh (g : X → ℝ) : mean q g = m⁻¹ * mean p g := by
      simp [q,mean,mul_assoc,mul_sum]
    have hs : Slice A d q := by
      refine ⟨hq,fun i => ?_⟩
      have hw : mean q (A i - fun _ => d i) = 0 := (hh (center A d i)).trans
        (by rw [he,mul_zero])
      rw [mean_sub,mean_const hq] at hw
      exact sub_eq_zero.mp hw
    have hu := h hs (by rw [hh];exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hm.le) ha)
    rw [hh] at hu
    exact nonpos_of_mul_nonpos_right hu (inv_pos.mpr hm)
  · intro h p hp ha
    exact h p hp.1.nn hp.zero ha

end

end Mettapedia.Combinatorics.WitnessRigidity.KernelLift
