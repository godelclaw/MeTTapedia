import MettapediaFourColor.LocalPortSectors
import MettapediaFourColor.EvenWheelAmbientModel

/-!
# Reconstructing the entire graph from a shell strategy

The exterior graph keeps all vertex names, isolating the deleted
vertices. Each change uses a component in this one graph. The final
colouring agrees with the last exterior state at every surviving
vertex, including those away from the boundary.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {n k : ℕ} [NeZero k]
open PhysicalKempeBoundary

def puncture {V : Type*} (G : SimpleGraph V) (x : V) : SimpleGraph V where
  Adj v w := v ∉ core G x ∧ w ∉ core G x ∧ G.Adj v w
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

namespace Layout
variable (L : Layout n k)
variable {V : Type} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : Index n, G.degree (petal R d (-i)) = L.width i + 4)
  (ord : L.Ordered)

omit [NeZero k] in
include degree geo in
theorem off (v : EvenWheelAmbientModel.Exterior R d (n := n)) : v.val ∉ core G d.fst := by
  refine not_or.mpr ⟨v.property.1,fun e => ?_⟩
  obtain ⟨i,h⟩ := WheelNeighborhood.covers R d geo.cyclic degree e
  exact v.property.2 i h.symm

theorem restore {q : V → Ink}
    (ok : Vertex.Proper (puncture G d.fst) q)
    (ready : L.Ready (q ∘ L.z geo d degree profile ord)) :
    ∃ full : G.Coloring Color, ∀ v ∉ core G d.fst, palette (full v) = q v := by
  obtain ⟨c,x,h⟩ := ready
  let p := fun v : EvenWheelAmbientModel.Exterior R d (n := n) => q v.val
  have proper : Vertex.Proper (EvenWheelAmbientModel.exterior R d) p :=
    fun {v w} e => ok ⟨off geo d degree v,off geo d degree w,e⟩
  have fill : Fill (EvenWheelAmbientModel.attach R d (n := n)) p c (fun i => x (-i)) := by
    intro i
    refine ⟨(h (-i)).1,?_,?_⟩
    · have a := (h (-(i+1))).2.1
      rwa [show -(i+1)+(1:Index n) = -i by abel, ne_comm] at a
    intro v hv
    have link : G.Adj (petal R d (- -i)) v.val := by rw [neg_neg]; exact hv
    obtain ⟨j,eq⟩ := L.seen geo d degree profile ord (-i) link (off geo d degree v)
    have t := (h (-i)).2.2 j
    rw [Function.comp_apply,eq] at t
    exact t
  obtain ⟨C,agrees,_⟩ := install proper fill
  let E := EvenWheelAmbientModel.iso R d geo.cyclic degree geo.triangular geo.triangle_facial
  let full : G.Coloring Color := .mk (fun v => C (E.symm v))
    (fun e => C.valid (E.symm.map_adj_iff.mpr e))
  refine ⟨full,fun v hv => ?_⟩
  let w : EvenWheelAmbientModel.Exterior R d (n := n) :=
    ⟨v,(not_or.mp hv).1,fun i e => (not_or.mp hv).2 (e.symm ▸ petal_adjacent R d i)⟩
  change palette (C (E.symm v)) = _
  rw [show E.symm v = Sum.inl w from E.symm_apply_apply (Sum.inl w)]
  exact agrees w

theorem proper {p : V → Ink} (ok : Vertex.Proper (puncture G d.fst) p) :
    Proper (p ∘ L.z geo d degree profile ord) := by
  intro j
  obtain ⟨i,h⟩ := L.forward geo d degree profile ord j
  exact ok ⟨(L.outermost geo d degree profile ord j).1,
    (L.outermost geo d degree profile ord (j+1)).1,(Corner.rotate R geo.triangular h).1.symm⟩

theorem deploy {T : Set (Index n)} (allow : L.Allowed T) (solve : L.Solves T)
    (divide : Divides (puncture G d.fst) (L.z geo d degree profile ord))
    (supply : Supply G d.fst) :
    ∃ p a q, Paint G d.fst (L.selected geo d degree profile ord T) p a ∧
      Vertex.Route (puncture G d.fst) p q ∧
      ∃ full : G.Coloring Color, ∀ v ∉ core G d.fst, palette (full v) = q v := by
  obtain ⟨p,a,paint,start⟩ := L.furnish geo d degree profile ord allow supply
  have ok : Vertex.Proper (puncture G d.fst) p := fun {_ _} e =>
    paint.proper _ _ e.1 e.2.1 e.2.2
  obtain ⟨q,r,h⟩ := solve _ (L.proper geo d degree profile ord ok) _ start divide p ok rfl
  exact ⟨p,a,q,paint,r,L.restore geo d degree profile ord (Vertex.route_proper ok r) h⟩

end Layout
end
end FourColor.Augment.Local.Port.Wheel
