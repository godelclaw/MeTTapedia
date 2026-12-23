import MettapediaFourColor.LocalPortRegionFamily

/-!
# A region omitting the centre

The remaining petals are all adjacent to the centre. It suffices
to find one such petal adjacent to the surviving exterior, since
deleting the core and any independent second layer leaves that
exterior connected.
-/
namespace FourColor.Augment.Local.Port.Region
open Equiv Equiv.Perm SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap QuotientDartGeometry SingleClusterQuotient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Wheel PhysicalKempeBoundary

variable {V : Type} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (con : G.Connected)

include geo con in
theorem attached {x y z : V} {K : Set V} (out : x ∉ K) (other : y ∉ K)
    (link : G.Adj x y) (bridge : G.Adj y z) (free : z ∉ K) (far : z ∉ core G x)
    (layer : Layer G x (K \ core G x)) : (G.induce Kᶜ).Connected := by
  let S := (core G x ∪ (K \ core G x))ᶜ
  have ext : (G.induce S).Connected := layer.outside geo con
  have sub : S ⊆ Kᶜ := by
    intro w hw h
    have hc := (not_or.mp hw).1
    exact (not_or.mp hw).2 ⟨h,hc⟩
  let c : (Kᶜ : Set V) := ⟨x,out⟩
  let a : (Kᶜ : Set V) := ⟨y,other⟩
  let b : S := ⟨z,not_or.mpr ⟨far,fun u => free u.1⟩⟩
  let lift (u : S) : (Kᶜ : Set V) := ⟨u.val,sub u.property⟩
  have walk {u v : S} (p : (G.induce S).Walk u v) : (G.induce Kᶜ).Reachable (lift u) (lift v) := by
    induction p with
    | nil => exact .refl _
    | cons h _ ih =>
      refine Reachable.trans ?_ ih
      exact Adj.reachable h
  have start : (G.induce Kᶜ).Reachable c (lift b) :=
    (show (G.induce Kᶜ).Reachable c a from Adj.reachable link).trans (Adj.reachable bridge)
  have reach (u : (Kᶜ : Set V)) : (G.induce Kᶜ).Reachable c u := by
    by_cases inside : u.val ∈ core G x
    · rcases inside with e|e
      · rw [show u = c from Subtype.ext e]
      exact Adj.reachable e
    let v : S := ⟨u.val,not_or.mpr ⟨inside,fun h => u.property h.1⟩⟩
    obtain ⟨p⟩ := ext.preconnected b v
    exact start.trans (walk p)
  let _ : Nonempty (Kᶜ : Set V) := ⟨c⟩
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

end
end FourColor.Augment.Local.Port.Region
