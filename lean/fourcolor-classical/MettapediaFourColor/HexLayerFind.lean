import MettapediaFourColor.HexLayerSide

/-!
# The six triangle tips are distinct and touch only their own rim edges
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexLayer
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open SimpleGraphDartRotation Region RimWord RingCut HexEar
variable {W : Type} {H : SimpleGraph W} {A B : Set W} {z y : Fin 6 → W} {v u : W}
  {ρ : Data H}

variable [Finite W] [H.LocallyFinite] (geo : WheelGeometricDomain.Data ρ)
    (s : Fence H A B z) (r : Ribbon H A z)
    (wide : ∀ i, Wide H A z i) (conn : H.Connected) (large : 3 ≤ A.ncard)
include geo s r wide conn large

theorem find : ∃ y, Strip H A B z y := by
  have pair (i : Fin 6) : ∃ v ∈ A, H.Adj (z (i - 1)) v ∧ H.Adj (z i) v := by
    obtain ⟨v,h,k⟩ := r.bond (i - 1)
    rw [sub_add_cancel] at k
    exact ⟨v,h.1,h.2,k.2⟩
  choose y m h g using pair
  refine ⟨y,s,m,?_⟩
  intro i j
  constructor
  · intro l
    have d : ∀ i j : Fin 6, j = i + 1 ∨ j = i - 1 - 1 ∨ j = i + 3 ∨
        j = i - 1 + 3 ∨ j = i ∨ i = j + 1 := by decide +kernel
    rcases d i j with rfl|rfl|rfl|rfl|u
    · exact (span s geo (wide i) r (m i) (h i) l).elim
    · exact (span s geo (wide (i - 1)) r (m i) l (by rw [sub_add_cancel]; exact g i)).elim
    · exact (no_diameter geo s (r.connected s conn) large i (m i) (g i) l).elim
    · exact (no_diameter geo s (r.connected s conn) large (i - 1) (m i) (h i) l).elim
    exact u
  rintro (rfl|e)
  · exact g _
  rw [eq_sub_of_add_eq e.symm]
  exact h i

end
end FourColor.Augment.Local.Port.Dual.Moment.HexLayer
