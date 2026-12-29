import Mettapedia.Combinatorics.WitnessRigidity.PercentBond
import Mettapedia.Combinatorics.WitnessRigidity.PercentOccupied

/-!
# Revealing occupied edges multiplies the residual odds by one hundred
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipEdge
open scoped Classical

noncomputable section

variable {I B : Type*} {G : I → I → Prop} {x y z : Bits I} {i j : I}
variable {H K T : Finset (I × I)} {p q : I × I} {a : ℝ} {m : Bits I → ℝ}

variable [Fintype I]

def showPins (K T : Finset (I × I)) :=
  cylinderId (fun _ => excluded (K \ T))

theorem showPins_eq : showPins K T x = showPins K T y ↔ Agrees y x (excluded (K \ T)) :=
  Stable.same (U := fun _ => excluded (K \ T)) (fun _ _ _ => rfl) _ _

def tilted (m : Bits I → ℝ) (K T : Finset (I × I)) (z : Bits I) :=
  posterior m (occupied K) (showPins K) T z

theorem tilted_support (hx : tilted m K T z x ≠ 0) :
    m x ≠ 0 ∧ T ⊆ occupied K x ∧ Agrees z x (excluded (K \ T)) := by
  obtain ⟨hl,hr,he⟩ := posterior_support hx
  exact ⟨hl,hr,showPins_eq.mp he⟩

theorem excluded_more (h : H ⊆ K) : excluded K ⊆ excluded H := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,fun p hp => (mem_filter.mp hi).2 p (h hp)⟩

/-- Only the exterior and the reported occupied edges are pinned.
The hypothesis on the selected subfamily is absent from the law. -/
theorem tilt_law (hg : Induced G K) (h : Law G (excluded K) y a m)
    (ht : Distribution (tilted m K T z)) :
    Law G (excluded (K \ T)) z (100*a) (tilted m K T z) := by
  refine ⟨ht,h.sym,h.loop,?_,?_⟩
  · intro x hx
    have hh := tilted_support hx
    exact ⟨(h.support hh.1).1,hh.2.2⟩
  intro i hi x ho hx
  obtain ⟨p,hp,hu⟩ := excluded_iff.mp hi
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  have he := occupied_erase hg h.sym hp hu hx ho
  have hv := h.switch (fun hh => hi (excluded_more sdiff_subset hh)) ho hx
  have hf : showPins K T (toggle i x) = showPins K T x :=
    showPins_eq.mpr ((agree_toggle hi _ _).mpr (fun _ _ => rfl))
  have hs := ticket_erase (occupied_active hp hu ho) hn
  simp only [tilted,posterior,message,hf,hv,he]
  split
  · rw [hs]
    ring
  · simp

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
