import MettapediaFourColor.ShortBoundaryThreeSevens
import MettapediaFourColor.StraightPoleEraseTait
import MettapediaFourColor.FanHoleFillBound

/-!
# An edge into a large vertex supplies a complete exterior colouring
-/
namespace FourColor.ShortBoundary

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24RotationCutDartDecomposition GoertzelV24TwoEdgeCutMinimality
open GoertzelV24RotationSystemPrimalGraphBacking GoertzelV24VertexSideReassembly
open GoertzelV24RotationSystemPrimalFaceTransport GoertzelV24SimpleGraphTaitBridge
open L0NativeMinimumPerimeter
open IntrinsicCliqueAtoms FourCycleDescent NativeTriangularDual
open GoertzelV24FaceBoundaryLinearAlgebra GoertzelV24OrbitFaceCycleSpaceEquality
open GoertzelV24PrimalCycleSpace

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)

local notation "R" => rotation.toRotationSystem
variable (core : Core G)

open Augment.Local Augment.Local.Port.Height.Flood FanHoleStar
set_option synthInstance.maxSize 4096

/-- The order on the smaller sphere counts actual darts and permits
the degree of an already large vertex to increase. -/
def FewerDarts (G : SimpleGraph V) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (K : SimpleGraph W) (r : Data K),
    SphericalSixStarSupply.Sphere K r → Nat.card K.Dart < Nat.card G.Dart →
    (LargeFaces K).card ≤ (LargeFaces G).card → K.Colorable 4

/-- The order on the smaller sphere remembers which surviving large
vertices used to be joined by an edge. -/
def FewerWithEdges (G : SimpleGraph V) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (K : SimpleGraph W) (r : Data K),
    SphericalSixStarSupply.Sphere K r → Nat.card K.Dart < Nat.card G.Dart →
    KeepsLarge G K → K.Colorable 4

/-- Retain the same vertex map both for large vertices and for the
closed neighbourhoods of potential centres of arbitrary degree. -/
def FewerWithStars (G : SimpleGraph V) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (K : SimpleGraph W) (r : Data K),
    SphericalSixStarSupply.Sphere K r → Nat.card K.Dart < Nat.card G.Dart →
    ∀ j : W ↪ V, (∀ v, 7 ≤ (K.neighborSet v).ncard → 7 ≤ (G.neighborSet (j v)).ncard) →
      KeepsLargeEdges G K j → Tracks G K j → K.Colorable 4

omit [Fintype V] [DecidableEq V] in
theorem FewerWithStars.cut (h : FewerWithStars G) : StarSmaller G :=
  fun K r s lt j bound edges => h K r s lt j (fun v high => high.trans (bound v)) edges

omit [DecidableEq V] in
theorem large_kept {W : Type} [Fintype W] {K : SimpleGraph W} (kept : KeepsLarge G K) :
    (LargeFaces K).card ≤ (LargeFaces G).card := by
  obtain ⟨j,bound,_⟩ := kept
  apply Finset.card_le_card_of_injOn j
  · intro v m
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    have hi := (Finset.mem_filter.mp m).2
    rw [← ncardDegree] at hi ⊢
    exact bound v hi
  exact j.injective.injOn

omit [DecidableEq V] in
theorem FewerDarts.keep (h : FewerDarts G) : FewerWithEdges G :=
  fun K r s lt kept => h K r s lt (large_kept kept)

omit [Fintype V] [DecidableEq V] in
theorem FewerWithEdges.cut (h : FewerWithEdges G) : EdgeSmaller G :=
  fun K r s lt j bound edges => h K r s lt ⟨j,fun v high => high.trans (bound v),edges⟩

include sphere core in
theorem two_sides : Sides G := by
  intro u v t x y h a b c e f g xt yt
  rcases third rotation sphere core h b a.symm with s|s <;>
    rcases third rotation sphere core h e c.symm with p|p <;>
    rcases third rotation sphere core h g f.symm with q|q <;> grind

include sphere core in
theorem erasure_stars (smaller : FewerWithStars G) : EraseLow G := by
  intro a i high ai low
  let d : G.Dart := ⟨(i,a),ai.symm⟩
  let n := G.degree i
  have base : 5 ≤ n := (core.2.2.1 i).trans_eq (G.degree_instance_independent i _ _)
  have last : n ≤ 6 := (G.degree_instance_independent i _ _).trans_le low
  have allowed : n = 5 ∨ n = 6 := by omega
  let _ : NeZero n := ⟨by omega⟩
  have geom := EulerianSphere.ofSimple rotation sphere
  have arity : EulerianSphere.degree (R) ((R).vertOf d) = n :=
    EulerianSimpleColouring.degree G rotation i
  have old : NativeSimpleCore.Simple (R) := fun x y l r => SimpleGraph.Dart.ext _ _ (Prod.ext l r)
  have bd := distinct_boundary (R) d geom arity allowed old
  have side : Sides (rotationPrimalGraph (R)) := by
    rw [EulerianSimpleColouring.primal]
    exact two_sides rotation sphere core
  let T := filled (R) d geom arity allowed bd
  let _ : Fintype (FillVertex (R) d) :=
    GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
      (fun v => v ≠ (R).vertOf d)
  let _ : Fintype (FillEdge (n := n) (R) d) :=
    GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
      (fun e => ∃ x, keep (n := n) (R) d x ∧ (R).edgeOf x = e)
  let K := rotationPrimalGraph T
  have ep := fill_injective (R) d geom arity allowed bd side old
  have big : 7 ≤ EulerianSphere.degree (R) (neighbour (n := n) (R) d 0) := by
    rw [EulerianSimpleColouring.degree]
    exact high
  let j : FillVertex (R) d ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have bound : (∀ v, 7 ≤ (K.neighborSet v).ncard → 7 ≤ (G.neighborSet (j v)).ncard) ∧
      KeepsLargeEdges G K j := by
    refine ⟨?_,?_⟩
    · intro v high
      change 7 ≤ (G.neighborSet v.val).ncard
      rw [ncardDegree] at high ⊢
      have ok := fill_bound (R) d geom arity allowed bd big ep v
        (high.trans_eq (K.degree_instance_independent v _ _))
      rwa [EulerianSimpleColouring.degree] at ok
    intro x y _ _ edge
    have before : (rotationPrimalGraph (R)).Adj x.val y.val := by
      rw [EulerianSimpleColouring.primal]
      exact edge
    have after := edge_preserved_away (R) d geom arity allowed bd
      x.property y.property before
    have fix (v : FillVertex (R) d) : vertexLabel (n := n) (R) d v.val = v :=
      Subtype.ext (label_retained (R) d v)
    rwa [fix x,fix y] at after
  have drop : Nat.card K.Dart + 6 = Nat.card G.Dart :=
    fill_drop (R) d geom arity allowed bd ep
  obtain ⟨c⟩ := smaller K (graphData T ep)
    (SimpleSphericalBacking.sphere T (sphere_filled (R) d geom arity allowed bd) ep)
    (by omega) j bound.1 bound.2 (by
      intro u
      left
      refine ⟨vertexLabel (n := n) (R) d u,fun x _ m => ?_⟩
      have fix : vertexLabel (n := n) (R) d (j x) = x := Subtype.ext (label_retained (R) d x)
      rcases m with rfl|e
      · exact Or.inl fix
      let t : G.Dart := ⟨(u,j x),e⟩
      have near : Near K (vertexLabel (n := n) (R) d u) (vertexLabel (n := n) (R) d (j x)) :=
        dart_edge_or_equal (R) d geom arity allowed bd t
      rwa [fix] at near)
  let code := (Fintype.equivFinOfCardEq (show Fintype.card Ink = 4 by decide)).symm
  refine ⟨fun x => code (c (vertexLabel (n := n) (R) d x)),?_⟩
  intro x y xy l r
  have before : (rotationPrimalGraph (R)).Adj x y := by
    rwa [EulerianSimpleColouring.primal]
  have after := edge_preserved_away (R) d geom arity allowed bd l r before
  exact code.injective.ne (c.valid after)

include sphere core in
theorem erasure_edges (smaller : FewerWithEdges G) : EraseLow G :=
  erasure_stars rotation sphere core (fun K r s lt j high keep _ =>
    smaller K r s lt ⟨j,high,keep⟩)

include sphere core in
theorem erasure (smaller : FewerDarts G) : EraseLow G :=
  erasure_edges rotation sphere core smaller.keep

end
end FourColor.ShortBoundary
