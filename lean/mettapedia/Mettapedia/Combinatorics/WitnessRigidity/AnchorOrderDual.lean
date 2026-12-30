import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderReduced

/-!
# Two-cycle tests and a finite potential certificate for balanced refinement
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

def Certificate (R : X → X → Prop) (c p : X → X → ℝ) :=
  ∃ (t : ℝ) (f : X → ℝ), 0 ≤ t ∧ ∀ i j, R i j → p i j ≤ adjust c t f i j

def totals (R : X → X → Prop) (c : X → X → ℝ) (C : Cycle R) := C.weight c

variable [Fintype X]

theorem Certificate.refines (h : Certificate R c p) : Refines R c R p := by
  obtain ⟨t,f,ht,he⟩ := h
  rintro n x y hb ⟨hr,hh⟩
  have hp : bill p x y ≤ bill (adjust c t f) x y :=
    sum_le_sum fun i _ => he _ _ (hr i)
  rw [hb.adjust] at hp
  exact ⟨hr,hp.trans (mul_nonpos_of_nonneg_of_nonpos ht hh)⟩

theorem certificate (hc : Normal c) (hp : Normal p)
    (h : Certified (totals R c) (totals R p)) : Certificate R c p := by
  let _ := cycles_finite R
  obtain ⟨t,ht,hh⟩ := h.bound
  obtain ⟨f,hf⟩ := scalar hc hp hh
  exact ⟨t,f,ht,hf⟩

theorem criterion (hc : Normal c) (hp : Normal p) :
    Refines R c R p ↔ Certified (totals R c) (totals R p) :=
  ⟨fun h => (test h).certified,fun h => (certificate hc hp h).refines⟩

theorem duality (hc : Normal c) (hp : Normal p) :
    Refines R c R p ↔ Certificate R c p :=
  ⟨fun h => certificate hc hp ((criterion hc hp).mp h),Certificate.refines⟩

theorem two_cycles (hc : Normal c) (hp : Normal p) :
    Refines R c R p ↔ Mixtures (totals R c) (totals R p) :=
  ⟨test,fun h => (criterion hc hp).mpr h.certified⟩

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
