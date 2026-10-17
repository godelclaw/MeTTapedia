import Mettapedia.GraphTheory.FourColor.SubcubicShoreBoundary
import Mettapedia.GraphTheory.FourColor.GoertzelV24CubicSmallBoundaryCycle
import Mettapedia.GraphTheory.FourColor.GoertzelV24SimpleGraphRotationEndpointInjective

/-! # Exact induced-graph backing for a literal retained shore

Keep precisely the original edges with both endpoints in a vertex side.
When that induced graph has no isolated vertices, its vertices and darts
are exactly those of the first-return edge-shore rotation. Reversal and
rotation are transported literally. In particular alternate endpoint paths
in the induced graph supply bridge-freeness of the retained rotation.
-/

namespace Mettapedia.GraphTheory.FourColor.InducedShoreRotation

open _root_.SimpleGraph SimpleGraphDartRotation
open EdgeShoreRotation PhysicalForkCodeCut PhysicalForkCodeEuler
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24OrbitFaceTwoSided
open GoertzelV24OrbitFaceWalk GoertzelV24RotationEdgeBridge
open GoertzelV24DeletedEdgeTrail

noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

local instance graphEdges : Fintype G.edgeSet := G.fintypeEdgeSet

/-- The full induced edge set, using original edge identifiers. -/
def keep (side : Set V) : Finset G.edgeSet :=
  Finset.univ.filter fun e => ∀ v ∈ e.val, v ∈ side

@[simp] theorem mem_keep_dart (side : Set V) (d : G.Dart) :
    (⟨d.edge, d.edge_mem⟩ : G.edgeSet) ∈ keep side ↔ d.fst ∈ side ∧ d.snd ∈ side := by
  simp only [keep, Finset.mem_filter, Finset.mem_univ, true_and,
    SimpleGraph.Dart.edge, Sym2.mem_iff]
  constructor
  · intro h
    exact ⟨h _ (Or.inl rfl), h _ (Or.inr rfl)⟩
  · rintro ⟨left, right⟩ v (rfl | rfl) <;> assumption

variable (data : Data G) (side : Set V)

abbrev LiteralDart := EdgeShoreRotation.Dart data.toRotationSystem (keep side)

/-- No retained dart or orientation is discarded by the induced graph. -/
def dartEquiv : LiteralDart data side ≃ (G.induce side).Dart where
  toFun d :=
    ⟨(⟨d.val.fst, ((mem_keep_dart side d.val).mp d.property).1⟩,
      ⟨d.val.snd, ((mem_keep_dart side d.val).mp d.property).2⟩), d.val.adj⟩
  invFun d :=
    ⟨⟨(d.fst.val, d.snd.val), d.adj⟩,
      (mem_keep_dart side _).mpr ⟨d.fst.property, d.snd.property⟩⟩
  left_inv d := by
    apply Subtype.ext
    apply SimpleGraph.Dart.ext
    rfl
  right_inv d := by
    apply SimpleGraph.Dart.ext
    rfl

/-- The induced edge recovers its original ambient edge label. -/
@[simp] theorem dart_edge_ambient (d : LiteralDart data side) :
    Sym2.map Subtype.val (dartEquiv data side d).edge = d.val.edge := rfl

/-- Touched vertices coincide with the complete prescribed side, rather
than a potentially smaller support. -/
theorem touched_iff
    (noIsolated : ∀ v ∈ side, ∃ w ∈ side, G.Adj v w) (v : V) :
    v ∈ touched data.toRotationSystem (keep side) ↔ v ∈ side := by
  constructor
  · intro h
    obtain ⟨d, hd, retained⟩ := mem_touched.mp h
    exact hd ▸ ((mem_keep_dart side d).mp retained).1
  · intro h
    obtain ⟨w, hw, adj⟩ := noIsolated v h
    exact mem_touched.mpr ⟨⟨(v, w), adj⟩, rfl,
      (mem_keep_dart side _).mpr ⟨h, hw⟩⟩

/-- The vertex equivalence retains every original vertex label. -/
def vertexEquiv
    (noIsolated : ∀ v ∈ side, ∃ w ∈ side, G.Adj v w) :
    EdgeShoreRotation.Vertex data.toRotationSystem (keep side) ≃ side where
  toFun v := ⟨v.val, (touched_iff data side noIsolated v.val).mp v.property⟩
  invFun v := ⟨v.val, (touched_iff data side noIsolated v.val).mpr v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (outer : LiteralDart data side)

abbrev literal := EdgeShoreRotation.toMap data.toRotationSystem (keep side) outer

/-- The induced graph inherits exactly the retained first-return rotation. -/
def inducedData : Data (G.induce side) where
  vertexRotation := (dartEquiv data side).permCongr (literal data side outer).rho
  vertexRotation_fst := by
    intro d
    apply Subtype.ext
    let back := (dartEquiv data side).symm d
    have h := congrArg Subtype.val ((literal data side outer).vert_rho back)
    change ((literal data side outer).rho back).val.fst = back.val.fst at h
    change ((dartEquiv data side ((literal data side outer).rho back)).fst).val = d.fst.val
    calc
      _ = back.val.fst := h
      _ = ((dartEquiv data side back).fst).val := rfl
      _ = d.fst.val := congrArg (fun x : (G.induce side).Dart => x.fst.val)
        ((dartEquiv data side).apply_symm_apply d)
  outer := dartEquiv data side outer

@[simp] theorem dart_alpha (d : LiteralDart data side) :
    dartEquiv data side ((literal data side outer).alpha d) =
      (inducedData data side outer).toRotationSystem.alpha (dartEquiv data side d) := by
  apply SimpleGraph.Dart.ext
  rfl

@[simp] theorem dart_rho (d : LiteralDart data side) :
    dartEquiv data side ((literal data side outer).rho d) =
      (inducedData data side outer).toRotationSystem.rho (dartEquiv data side d) := by
  change dartEquiv data side ((literal data side outer).rho d) =
    (dartEquiv data side).permCongr (literal data side outer).rho (dartEquiv data side d)
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]

@[simp] theorem dart_vertex
    (noIsolated : ∀ v ∈ side, ∃ w ∈ side, G.Adj v w)
    (d : LiteralDart data side) :
    vertexEquiv data side noIsolated ((literal data side outer).vertOf d) =
      (inducedData data side outer).toRotationSystem.vertOf (dartEquiv data side d) := rfl

/-- Both presentations have the very same induced primal graph. -/
def primalIso (noIsolated : ∀ v ∈ side, ∃ w ∈ side, G.Adj v w) :
    rotationPrimalGraph (literal data side outer) ≃g
      rotationPrimalGraph (inducedData data side outer).toRotationSystem :=
  RotationSystemExactTransport.primalIso
    (literal data side outer) (inducedData data side outer).toRotationSystem
    (dartEquiv data side) (vertexEquiv data side noIsolated)
    (dart_alpha data side outer) (dart_vertex data side outer noIsolated)

/-- Source connectedness supplies connectedness of the retained edge shore. -/
theorem shore_connected (connected : (G.induce side).Connected) :
    ShoreConnected data.toRotationSystem (keep side) := by
  let hom : G.induce side →g shoreGraph data.toRotationSystem (keep side) :=
    { toFun := Subtype.val
      map_rel' := by
        intro u v adj
        exact ⟨⟨(u.val, v.val), adj⟩,
          (mem_keep_dart side _).mpr ⟨u.property, v.property⟩, rfl, rfl⟩ }
  intro u v hu hv
  have inSide (x : V) (hx : x ∈ touched data.toRotationSystem (keep side)) : x ∈ side := by
    obtain ⟨d, hd, retained⟩ := mem_touched.mp hx
    exact hd ▸ ((mem_keep_dart side d).mp retained).1
  exact (connected ⟨u, inSide u hu⟩ ⟨v, inSide v hv⟩).map hom

/-- Alternate paths after each actual induced-edge deletion give the
retained rotation's bridge-free property, with no geometric assumption
added at the representation boundary. -/
theorem bridge_free
    (noIsolated : ∀ v ∈ side, ∃ w ∈ side, G.Adj v w)
    (paths : ∀ d : (G.induce side).Dart,
      ((G.induce side).deleteEdges {d.edge}).Reachable d.fst d.snd) :
    EdgeBridgeFree (literal data side outer) := by
  let target := inducedData data side outer
  have targetFree : EdgeBridgeFree target.toRotationSystem := by
    intro d
    rw [edgeDeletedPrimalGraph_toRotationSystem_eq]
    exact paths d
  let de := dartEquiv data side
  let ve := vertexEquiv data side noIsolated
  apply RotationSystemExactTransport.bridgeFree target.toRotationSystem
    (literal data side outer) de.symm ve.symm _ _ targetFree
  · intro d
    apply Subtype.ext
    apply SimpleGraph.Dart.ext
    rfl
  · intro d
    apply Subtype.ext
    rfl

/-- A connected side containing a cycle has no isolated vertices. This
supplies the representation premise from independent geometry. -/
theorem no_isolated_of_connected_cycle
    (connected : (G.induce side).Connected)
    (cyclic : HasCycleOnSide G (fun v => v ∈ side)) :
    ∀ v ∈ side, ∃ w ∈ side, G.Adj v w := by
  obtain ⟨root, _rootSide, p, cycle, allSide⟩ := cyclic
  have length := cycle.three_le_length
  have different : p.getVert 1 ≠ p.getVert 2 := by
    intro equal
    have h := cycle.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) equal
    omega
  let a : side := ⟨p.getVert 1, allSide _ (p.getVert_mem_support _)⟩
  let b : side := ⟨p.getVert 2, allSide _ (p.getVert_mem_support _)⟩
  letI : Nontrivial side := ⟨⟨a, b, fun h => different (congrArg Subtype.val h)⟩⟩
  intro v hv
  obtain ⟨w, adj⟩ := connected.preconnected.exists_adj_of_nontrivial (⟨v, hv⟩ : side)
  exact ⟨w.val, w.property, adj⟩

/-- A cycle supplies a real retained dart, so the resulting boundary-cycle
statement has a nonempty carrier. -/
theorem exists_outer_of_cycle
    (cyclic : HasCycleOnSide G (fun v => v ∈ side)) :
    Nonempty (LiteralDart data side) := by
  obtain ⟨root, _rootSide, p, cycle, allSide⟩ := cyclic
  have dartsNonempty : p.darts ≠ [] :=
    SimpleGraph.Walk.darts_eq_nil.not.mpr cycle.not_nil
  let d := p.darts.head dartsNonempty
  have member : d ∈ p.darts := List.head_mem dartsNonempty
  exact ⟨⟨d, (mem_keep_dart side d).mpr
    ⟨allSide _ (p.dart_fst_mem_support_of_mem_darts member),
      allSide _ (p.dart_snd_mem_support_of_mem_darts member)⟩⟩⟩

/-- Native graph geometry supplies every premise of the two-sided retained
rotation, before translating it back to the same induced graph. -/
theorem induced_two_sided
    (sphere : GoertzelV24TwoEdgeCutMinimality.BridgelessSphericalCubicMapData data.toRotationSystem)
    (connected : (G.induce side).Connected)
    (cyclic : HasCycleOnSide G (fun v => v ∈ side))
    (paths : ∀ d : (G.induce side).Dart,
      ((G.induce side).deleteEdges {d.edge}).Reachable d.fst d.snd) :
    OrbitFacesTwoSided (inducedData data side outer).toRotationSystem := by
  have noIsolated := no_isolated_of_connected_cycle side connected cyclic
  have free := bridge_free data side outer noIsolated paths
  have two := SubcubicShoreBoundary.two_sided data.toRotationSystem (keep side) outer
    sphere.spherical sphere.primalConnected sphere.vertexRotationCyclic
    (shore_connected data side connected) free
  exact RotationSystemExactTransport.twoSided (literal data side outer)
    (inducedData data side outer).toRotationSystem (dartEquiv data side)
    (dart_alpha data side outer) (dart_rho data side outer) two

/-- The cycles lie in the original induced graph, with its exactly
transported first-return darts and complete facial edge support. -/
theorem rooted_cycle
    (sphere : GoertzelV24TwoEdgeCutMinimality.BridgelessSphericalCubicMapData data.toRotationSystem)
    (connected : (G.induce side).Connected)
    (cyclic : HasCycleOnSide G (fun v => v ∈ side))
    (paths : ∀ d : (G.induce side).Dart,
      ((G.induce side).deleteEdges {d.edge}).Reachable d.fst d.snd)
    (root : (G.induce side).Dart) :
    ∃ p : (G.induce side).Walk root.fst root.fst,
      p.IsCycle ∧ p.darts = faceOrbitDarts (inducedData data side outer) root ∧
      (∀ edge : (G.induce side).edgeSet,
        edge.val ∈ p.edges ↔ edge ∈ orbitFaceBoundary
          (inducedData data side outer).toRotationSystem
          (dartOrbitFace (inducedData data side outer).toRotationSystem root)) := by
  have two := induced_two_sided data side outer sphere connected cyclic paths
  have degree (v : side) : (incidentEdgeFinset (G.induce side) v).card ≤ 3 := by
    let mapNeighbor : (G.induce side).neighborSet v → G.neighborSet v.val :=
      fun w => ⟨w.val.val, w.property⟩
    have injective : Function.Injective mapNeighbor := by
      intro x y equal
      have values : x.val.val = y.val.val :=
        congrArg (fun z : G.neighborSet v.val => z.val) equal
      exact Subtype.ext (Subtype.ext values)
    have original :=
      GoertzelV24SimpleGraphTaitBridge.incidentEdgeFinset_card_eq_three_of_toRotationSystem_isCubic
        data sphere.spherical.cubic v.val
    rw [incidentEdgeFinset_card_eq_degree] at original ⊢
    calc
      (G.induce side).degree v = Fintype.card ((G.induce side).neighborSet v) :=
        (SimpleGraph.degree_instance_independent v _ _).trans
          ((G.induce side).card_neighborSet_eq_degree v).symm
      _ ≤ Fintype.card (G.neighborSet v.val) :=
        Fintype.card_le_of_injective mapNeighbor injective
      _ = G.degree v.val := G.card_neighborSet_eq_degree v.val
      _ = 3 := (SimpleGraph.degree_instance_independent v.val _ _).trans original
  exact exists_rootedFaceCycle_of_degree_le_three
    (inducedData data side outer) degree two root

end
end Mettapedia.GraphTheory.FourColor.InducedShoreRotation
