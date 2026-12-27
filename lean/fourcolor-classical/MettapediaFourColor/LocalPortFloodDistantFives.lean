import MettapediaFourColor.LocalPortFloodPentagonExcess

/-!
# Pentagons outside the first two layers
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel
open EvenWheelBoundaryReading Fin.NatCast
open Crown (ink)
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


open SimpleGraphDartRotation
variable [H.LocallyFinite] {v p : W}

def CloseTwo (H : SimpleGraph W) (v p : W) :=
  v ∈ Wheel.core H p ∨ ∃ s, H.Adj p s ∧ H.Adj s v

theorem Belt.near (b : Belt H v) (high : 7 ≤ H.degree v) (five : H.degree p = 5)
    (close : CloseTwo H v p) : SharedSite H v p := by
  have far : v ∉ Wheel.core H p := by
    rintro (rfl|e)
    · omega
    have := b.first _ e.symm
    omega
  obtain ⟨s,a,e⟩ := close.resolve_left far
  refine ⟨far,?_⟩
  by_contra absent
  have only (t) (l : H.Adj p t) (r : H.Adj v t) : t = s :=
    Classical.byContradiction fun d => absent ⟨t,s,d,l,a,r.symm,e⟩
  have := b.single p s a e far only
  omega

variable [Fintype W]

def DistantFives (H : SimpleGraph W) [H.LocallyFinite] (v : W) :=
  Finset.univ.filter fun p => H.degree p = 5 ∧ ¬CloseTwo H v p

theorem Belt.outside {R : Data H} (b : Belt H v) (geo : WheelGeometricDomain.Data R)
    (high : 7 ≤ H.degree v)
    (count : H.degree v + 6 ≤ (Finset.univ.filter fun p => H.degree p = 5).card) :
    6 ≤ (DistantFives H v).card := by
  let A := Finset.univ.filter fun p => H.degree p = 5 ∧ CloseTwo H v p
  have bound : A.card ≤ H.degree v := by
    apply shared_capacity geo
    intro p m
    obtain ⟨_,i,j⟩ := Finset.mem_filter.mp m
    exact b.near high i j
  have cover : (Finset.univ.filter fun p => H.degree p = 5) ⊆ A ∪ DistantFives H v := by
    intro p m
    obtain ⟨z,f⟩ := Finset.mem_filter.mp m
    by_cases h : CloseTwo H v p
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨z,f,h⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨z,f,h⟩)
  have := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  omega

end Flood

end
end FourColor.Augment.Local.Port.Height
