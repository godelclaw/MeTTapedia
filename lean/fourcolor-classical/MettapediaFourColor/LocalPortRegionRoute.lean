import MettapediaFourColor.LocalPortRegionRequests

/-!
# A path test for existence of a successful partner

Use the full dual graph for the path and the regions of the fixed
matching for the constraints. Only the faces along one connecting
walk have to agree. No target matching or colouring is supplied.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
namespace Bank
variable {d : K.Dart} {B E J : Face D → F2} {u v : Face D} {N : SimpleGraph V}

variable {S : Set (Face D)}

def withinSet (D : Data K) (S : Set (Face D)) (u v : Face D) :=
  (seams D K).Adj u v ∧ u ∈ S ∧ v ∈ S

structure Joins (d : K.Dart) (S : Set (Face D)) : Prop where
  start : tip D d ∈ S
  stop : tip D d.symm ∈ S
  route : Relation.ReflTransGen (withinSet D S) (tip D d) (tip D d.symm)

theorem Sheet.on_path (h : Sheet D F d N B) (z : ∀ a ∈ S, B a = 0)
    (e : withinSet D S u v) : (seams D N).Adj u v := by
  obtain ⟨⟨b,a,_,rfl,rfl⟩,s,t⟩ := e
  exact ⟨b,a,(h.read a).mpr ((z _ s).trans (z _ t).symm),rfl,rfl⟩

include sphere g in
theorem Joins.finish (j : Joins d S) (h : Sheet D F d N B) (z : ∀ a ∈ S, B a = 0) :
    Ready K N := by
  apply (connection sphere g h.partner.symm).mpr
  suffices ∀ v, Relation.ReflTransGen (withinSet D S) (tip D d) v →
      (seams D N).Reachable (tip D d) v from this _ j.route
  intro v e
  induction e with
  | refl => exact .refl _
  | tail _ a ih => exact ih.trans (h.on_path z a).reachable

include sphere g in
theorem Sheet.joins (h : Sheet D F d N B) (ok : Ready K N) :
    Joins d {u | B u = 0} := by
  refine ⟨h.low sphere g,h.reverse.low sphere g,?_⟩
  have p := (connection sphere g h.partner.symm).mp ok
  change (seams D N).Reachable (tip D d) (tip D d.symm) at p
  rw [reachable_iff_reflTransGen] at p
  suffices ∀ v, Relation.ReflTransGen (seams D N).Adj (tip D d) v →
      Relation.ReflTransGen (withinSet D {u | B u = 0}) (tip D d) v ∧ B v = 0 from (this _ p).1
  intro v e
  induction e with
  | refl => exact ⟨.refl,h.low sphere g⟩
  | tail _ a ih =>
    obtain ⟨ne,b,f,rfl,rfl⟩ := a
    have eq := ((h.read b).mp f).symm.trans ih.2
    exact ⟨ih.1.tail ⟨⟨ne,b,b.adj,rfl,rfl⟩,ih.2,eq⟩,eq⟩

include sphere g in
theorem route_iff (p : Sheet D F d N B) :
    (∃ S, Joins d S ∧ Consistent F d B S) ↔
      ∃ M, Partner K F M d.fst d.snd ∧ Ready K M := by
  constructor
  · rintro ⟨S,j,c⟩
    obtain ⟨M,E,h,z⟩ := (together sphere g p j.start j.stop).mp c
    exact ⟨M,h.partner,j.finish sphere g h z⟩
  rintro ⟨M,q,a⟩
  obtain ⟨E,k⟩ := sheet sphere g q
  have j := k.joins sphere g a
  exact ⟨_,j,(together sphere g p j.start j.stop).mpr ⟨M,E,k,fun _ e => e⟩⟩

end Bank

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
