import MettapediaFourColor.TwinEarPacking
import MettapediaFourColor.HexEarAutomatic

/-!
# Each split tip supplies two interior neighbours
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexEar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region RimWord RingCut
open SimpleGraphDartRotation
variable {W : Type} {H : SimpleGraph W} {A B L R : Set W} {z z' : Fin 6 → W} {x y : W} {ρ : Data H}

namespace Twin

variable (e : Slide H A B z z')
include e

theorem Slide.locate {i : Fin 6} (k : i = 0 ∨ i = 3) (a : H.Adj (z i) x)
    (t : x ≠ z' i) (l : x ≠ z (i + 1)) (r : x ≠ z (i - 1)) : x ∈ A := by
  by_contra n
  have out : x ∉ bank B z' := by
    intro m
    have d : z i ∈ bank A z := k.elim (fun h => .inl (congrArg z h))
      (fun h => .inr (.inl (congrArg z h)))
    have no := fun f => e.second.cut d f a
    rcases m with g|g|m
    · rcases k with rfl|rfl
      · exact t g
      exact e.right (g ▸ a)
    · rcases k with rfl|rfl
      · exact e.left (g ▸ a)
      exact t g
    exact no m
  obtain ⟨j,rfl⟩ := e.first.all x out n
  rcases e.first.chord _ _ a with p|p
  · exact l (congrArg z p)
  · exact r (congrArg z (eq_sub_of_add_eq p.symm))

variable [H.LocallyFinite] (geo : WheelGeometricDomain.Data ρ)
include geo

theorem Slide.wide (i : Fin 6) (k : i = 0 ∨ i = 3) : Wide H A z i := by
  have n := geo.minimum_degree (z i)
  obtain ⟨x,g,t,l,r,_⟩ := spare (z i) (z' i) (z (i + 1)) (z (i - 1)) (z i) n
  obtain ⟨y,h,u,m,q,d⟩ := spare (z i) (z' i) (z (i + 1)) (z (i - 1)) x n
  exact ⟨x,⟨e.locate k g t l r,g⟩,y,⟨e.locate k h u m q,h⟩,d.symm⟩

theorem Slide.site : RingCut.Site H (bank B z') A (z 0) := by
  obtain ⟨v,h,_⟩ := e.wide geo 0 (.inl rfl)
  exact ⟨⟨_,.inl rfl,e.join⟩,v,h.1,h.2⟩

variable [Finite W] (conn : H.Connected)
include conn

theorem Slide.poles : ∃ L R, Poles H A z L R :=
  obtainPoles geo e.first.symm
    (e.first.symm.ribbon geo.cyclic geo.triangular (e.site geo).symm)
    (e.wide geo 0 (.inl rfl)) (e.wide geo 3 (.inr rfl)) conn

theorem Slide.solid : Solid H (bank B z') :=
  (e.first.ribbon geo.cyclic geo.triangular (e.site geo)).connected e.first conn

theorem Slide.colour (small : Supply H)
    (l : PlanarCuts (erase H (· ∉ sideSet B z')) z)
    (r : PlanarCuts (erase H (· ∉ sideSet A z)) z') :
    ∃ c, Vertex.Proper H c := by
  obtain ⟨p,q,m,n,h⟩ := agree (e.expected (e.flip.poles geo conn) small conn l)
    (e.flip.expected (e.poles geo conn) small conn r)
  exact e.glue m n h

end Twin

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
