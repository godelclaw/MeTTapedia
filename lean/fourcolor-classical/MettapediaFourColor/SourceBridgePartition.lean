import MettapediaFourColor.BridgeVertexSplit
import MettapediaFourColor.SourceRegionMarkedSix
import MettapediaFourColor.TriangularFaceVertices

/-!
# Actual source shores and connected exteriors at an induced bridge

The original triangular face through the bridge has its third vertex
outside the region. It connects both bridge shores to the original
exterior. The two induced shore graphs and their exact cardinalities
transport through literal subtype isomorphisms.
-/
namespace FourColor.SourceBridgePartition

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} {G : SimpleGraph V}
  (side : V → Prop) (u v : {x | side x})

abbrev regionGraph := G.induce (side : Set V)
def first (x : V) : Prop := ∃ h : side x,
  BridgeVertexSplit.left (regionGraph (G := G) side) u v ⟨x,h⟩
def second (x : V) : Prop := side x ∧ ¬ first (G := G) side u v x

local notation "H" => regionGraph (G := G) side
local notation "S" => first (G := G) side u v
local notation "T" => second (G := G) side u v
local notation "L" => BridgeVertexSplit.left H u v

def firstIso : G.induce {x | S x} ≃g (H).induce {x | L x} where
  toFun x := ⟨⟨x.val,x.property.choose⟩,x.property.choose_spec⟩
  invFun x := ⟨x.val.val,x.val.property,x.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_rel_iff' := Iff.rfl

def secondIso : G.induce {x | T x} ≃g (H).induce {x | ¬ L x} where
  toFun x := ⟨⟨x.val,x.property.1⟩,fun member => x.property.2 ⟨x.property.1,member⟩⟩
  invFun x := ⟨x.val.val,x.val.property,fun member => x.property member.choose_spec⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_rel_iff' := Iff.rfl

theorem first_subset (x : V) (member : S x) : side x := member.choose

theorem second_subset (x : V) (member : T x) : side x := member.1

theorem at_first : S u.val := ⟨u.property,.rfl⟩

theorem at_second (bridge : (H).IsBridge s(u, v)) : T v.val :=
  ⟨v.property,fun member => bridge member.choose_spec⟩

theorem first_connected : (G.induce {x | S x}).Connected :=
  (firstIso (G := G) side u v).connected_iff.mpr (BridgeVertexSplit.left_connected H u v)

theorem second_connected (connected : (H).Connected) (bridge : (H).IsBridge s(u, v)) :
    (G.induce {x | T x}).Connected :=
  (secondIso (G := G) side u v).connected_iff.mpr
    (BridgeVertexSplit.right_connected H u v connected bridge)

theorem crossing (bridge : (H).IsBridge s(u, v))
    (a b : V) (onFirst : S a) (onSecond : T b) (edge : G.Adj a b) :
    a = u.val ∧ b = v.val := by
  obtain ⟨aSide,aLeft⟩ := onFirst
  have bRight : ¬ L ⟨b,onSecond.1⟩ := fun h => onSecond.2 ⟨onSecond.1,h⟩
  have pair := BridgeVertexSplit.unique_crossing H u v bridge ⟨a,aSide⟩ ⟨b,onSecond.1⟩
    aLeft bRight edge
  exact ⟨congrArg Subtype.val pair.1,congrArg Subtype.val pair.2⟩

theorem vertex_count [Finite V] :
    Nat.card {x // S x} + Nat.card {x // T x} = Nat.card {x // side x} := by
  have count : Nat.card {x : {x | side x} // L x} +
      Nat.card {x : {x | side x} // ¬ L x} = Nat.card {x // side x} := by
    convert BridgeVertexSplit.vertex_count H u v using 1 <;> rfl
  have a : Nat.card {x // S x} = Nat.card {x : {x | side x} // L x} :=
    Nat.card_congr (firstIso (G := G) side u v).toEquiv
  have b : Nat.card {x // T x} = Nat.card {x : {x | side x} // ¬ L x} :=
    Nat.card_congr (secondIso (G := G) side u v).toEquiv
  omega

theorem edge_count [Finite V] (adjacent : G.Adj u.val v.val) (bridge : (H).IsBridge s(u, v)) :
    Nat.card (G.induce {x | S x}).edgeSet + Nat.card (G.induce {x | T x}).edgeSet + 1 =
      Nat.card (G.induce {x | side x}).edgeSet := by
  have count : Nat.card ((H).induce {x | L x}).edgeSet +
      Nat.card ((H).induce {x | ¬ L x}).edgeSet + 1 =
      Nat.card (G.induce {x | side x}).edgeSet :=
    BridgeVertexSplit.edge_count H u v adjacent bridge
  have a : Nat.card (G.induce {x | S x}).edgeSet =
      Nat.card ((H).induce {x | L x}).edgeSet :=
    Nat.card_congr (firstIso (G := G) side u v).mapEdgeSet
  have b : Nat.card (G.induce {x | T x}).edgeSet =
      Nat.card ((H).induce {x | ¬ L x}).edgeSet :=
    Nat.card_congr (secondIso (G := G) side u v).mapEdgeSet
  omega

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)

include sphere in
theorem triangle (a b : V) (edge : G.Adj a b) :
    ∃ w, G.Adj a w ∧ G.Adj b w := by
  let R := rotation.toRotationSystem
  let d : G.Dart := ⟨(a,b),edge⟩
  let e := (R).phi d
  let f := (R).phi e
  have atB : e.fst = b := (R).vert_rho _
  have atW : f.fst = e.snd := (R).vert_rho _
  have atA : f.snd = a := by
    have atNext : ((R).phi f).fst = f.snd := (R).vert_rho _
    have closed := EulerianDartGeometry.triangular R (EulerianSphere.ofSimple rotation sphere) d
    rw [closed] at atNext
    exact atNext.symm
  refine ⟨e.snd,?_,?_⟩
  · have edge := f.adj.symm
    rwa [atA,atW] at edge
  · exact atB ▸ e.adj

include sphere in
theorem exterior_contact (adjacent : G.Adj u.val v.val) (bridge : (H).IsBridge s(u, v)) :
    ∃ w, ¬ side w ∧ G.Adj u.val w ∧ G.Adj v.val w := by
  obtain ⟨w,firstEdge,lastEdge⟩ := triangle rotation sphere u.val v.val adjacent
  refine ⟨w,?_,firstEdge,lastEdge⟩
  intro within
  by_cases onFirst : S w
  · have equal := (crossing (G := G) side u v bridge w v.val onFirst
      (at_second (G := G) side u v bridge) lastEdge.symm).1
    exact firstEdge.ne equal.symm
  · have equal := (crossing (G := G) side u v bridge u.val w
      (at_first (G := G) side u v) ⟨within,onFirst⟩ firstEdge).2
    exact lastEdge.ne equal.symm

include sphere in
theorem exteriors (connected : (H).Connected)
    (outside : (G.induce {x | ¬ side x}).Connected)
    (adjacent : G.Adj u.val v.val) (bridge : (H).IsBridge s(u, v)) :
    (G.induce {x | ¬ S x}).Connected ∧ (G.induce {x | ¬ T x}).Connected := by
  obtain ⟨w,away,firstEdge,lastEdge⟩ := exterior_contact side u v rotation sphere adjacent bridge
  have joinFirst := SimpleGraph.connected_induce_union outside.preconnected
    (first_connected (G := G) side u v).preconnected away
    (at_first (G := G) side u v) firstEdge.symm
  have joinSecond := SimpleGraph.connected_induce_union outside.preconnected
    (second_connected (G := G) side u v connected bridge).preconnected away
    (at_second (G := G) side u v bridge) lastEdge.symm
  constructor
  · exact (RootedCutSaturation.induce_connected_congr (G := G)
      (first := fun x => ¬ S x) (second := fun x => ¬ side x ∨ T x)
      (fun x => by
        have included := first_subset (G := G) side u v x
        dsimp only [second]
        tauto)).mpr joinSecond
  · exact (RootedCutSaturation.induce_connected_congr (G := G)
      (first := fun x => ¬ T x) (second := fun x => ¬ side x ∨ S x)
      (fun x => by
        have included := first_subset (G := G) side u v x
        dsimp only [second]
        tauto)).mpr joinFirst

include sphere in
theorem star_shores (adjacent : G.Adj u.val v.val) (bridge : (H).IsBridge s(u, v))
    (root : V) (within : side root) (star : ∀ x, G.Adj root x → side x) :
    (S root ∧ ∀ x, G.Adj root x → S x) ∨ (T root ∧ ∀ x, G.Adj root x → T x) := by
  obtain ⟨w,away,firstEdge,lastEdge⟩ := exterior_contact side u v rotation sphere adjacent bridge
  have notFirst : root ≠ u.val := by
    intro same
    exact away (star w (same.symm ▸ firstEdge))
  have notLast : root ≠ v.val := by
    intro same
    exact away (star w (same.symm ▸ lastEdge))
  by_cases first : S root
  · apply Or.inl
    refine ⟨first,?_⟩
    intro x edge
    by_contra absent
    exact notFirst (crossing (G := G) side u v bridge root x first ⟨star x edge,absent⟩ edge).1
  · apply Or.inr
    refine ⟨⟨within,first⟩,?_⟩
    intro x edge
    refine ⟨star x edge,?_⟩
    intro member
    exact notLast (crossing (G := G) side u v bridge x root member ⟨within,first⟩ edge.symm).2

end
end FourColor.SourceBridgePartition
