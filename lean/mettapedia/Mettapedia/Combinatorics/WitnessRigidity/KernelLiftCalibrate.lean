import Mettapedia.Combinatorics.WitnessRigidity.KernelLiftPrice

/-!
# When a single threshold forces preservation of the actual price
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.KernelLift
open Finset JointTest LinearBudget
open scoped Classical

variable {I J X Y : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]

noncomputable section

variable {A : I → X → ℝ} {d : I → ℝ} {a f p : X → ℝ}

def Calibrated (A : I → X → ℝ) (d : I → ℝ) (a f : X → ℝ) :=
  (∃ p, Slice A d p ∧ mean p f = mean p a ∧ 0 < mean p a) ∧
  (∃ q, Slice A d q ∧ mean q f = mean q a ∧ mean q a < 0)

def Contact (A : I → X → ℝ) (d : I → ℝ) (a f : X → ℝ) :=
  ∃ p, Slice A d p ∧ Full p ∧ mean p f = mean p a

theorem Calibrated.unit (h : Calibrated A d a f) {c : ℝ} (hc : Bound A d a f c) : c = 1 := by
  obtain ⟨⟨p,hp,he,h₀⟩,⟨q,hq,hu,h₁⟩⟩ := h
  have ha := hc.estimate hp
  have hb := hc.estimate hq
  rw [he] at ha
  rw [hu] at hb
  exact le_antisymm (le_of_mul_le_mul_right (by linarith : c * -mean q a ≤ 1 * -mean q a)
    (neg_pos.mpr h₁)) (le_of_mul_le_mul_right (by linarith : 1 * mean p a ≤ c * mean p a) h₀)

theorem calibrated (h : Calibrated A d a f) :
    Accepts A d a f ↔ ∀ ⦃p⦄, Slice A d p → mean p f ≤ mean p a := by
  constructor
  · intro ht p hp
    obtain ⟨c,hc⟩ := certificate.mp ht
    simpa [h.unit hc] using hc.estimate hp
  · exact fun he _ hp hh => (he hp).trans hh

theorem contact (h : Calibrated A d a f) (ht : Contact A d a f) :
    Accepts A d a f ↔ ∀ ⦃p⦄, Slice A d p → mean p f = mean p a := by
  constructor
  · intro he q hq
    obtain ⟨c,hc⟩ := certificate.mp he
    have hu := h.unit hc
    subst c
    obtain ⟨u,_,hw⟩ := hc
    obtain ⟨p,hp,hs,hf⟩ := ht
    let g := a + charge univ u (center A d)
    have hm (r) (hr : Slice A d r) : mean r g = mean r a := by
      unfold g
      rw [mean_add,hr.charge_zero,add_zero]
    have hn (x) : f x ≤ g x := by simpa [g] using hw x
    have hh : f = g := by
      funext x
      by_contra ht
      have hh : 0 < mean p (g-f) := by
        exact sum_pos' (fun y _ => mul_nonneg (hp.1.nn y) (sub_nonneg.mpr (hn y)))
          ⟨x,mem_univ _,mul_pos (hs x) (sub_pos.mpr (lt_of_le_of_ne (hn x) ht))⟩
      rw [mean_sub,hm _ hp,hf,sub_self] at hh
      exact lt_irrefl _ hh
    rw [hh,hm _ hq]
  · exact fun he _ hp hh => (he hp).le.trans hh

end

end Mettapedia.Combinatorics.WitnessRigidity.KernelLift
