import MettapediaFourColor.LocalPortFloodSixBeyond

/-!
# Two private sites with different first steps cannot touch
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


open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap

/-- Only one common neighbour of x and v, specified by s. -/
structure Ray (H : SimpleGraph W) (v s x : W) : Prop where
  edge : H.Adj s v
  stem : H.Adj x s
  far : v ∉ Wheel.core H x
  one : ∀ t, H.Adj x t → H.Adj v t → t = s

variable {v s t x y p : W}

theorem Ray.disjoint (a : Ray H v s x) (b : Ray H v t y) (d : s ≠ t) : x ≠ y := by
  rintro rfl
  exact d (b.one s a.stem a.edge.symm)

theorem Ray.apart (a : Ray H v s x) (b : Ray H v t y) (d : s ≠ t)
    (ac : Across H) : ¬ H.Adj x y := by
  intro contact
  obtain ⟨z,u,h,g,_⟩ := ac a.edge a.stem.symm contact b.edge.symm b.stem d
    (fun h => a.far (.inr (h.symm ▸ b.edge)))
    (fun h => b.far (.inl h))
    (fun h => b.far (.inr h.symm)) (fun h => d (b.one _ h.symm a.edge.symm))
    (fun h => a.far (.inr h))
  exact u.ne (a.one _ h g).symm

variable [H.LocallyFinite] {R : Data H}

theorem Belt.ray (b : Belt H v) (far : ¬CloseTwo H v p)
    (five : H.degree p = 5) (pet : H.Adj p x) (stem : H.Adj x s) (link : H.Adj s v) :
    Ray H v s x := by
  have off : v ∉ Wheel.core H x := by
    rintro (eq|e)
    · exact far (.inl (.inr (eq.symm ▸ pet)))
    exact far (.inr ⟨_,pet,e⟩)
  refine ⟨link,stem,off,?_⟩
  intro t l r
  by_contra d
  have := b.beyond x ⟨off,t,s,d,l,stem,r.symm,link⟩ p pet.symm
  omega

end Flood

end
end FourColor.Augment.Local.Port.Height
