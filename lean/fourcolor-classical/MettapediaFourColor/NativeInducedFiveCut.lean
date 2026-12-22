import MettapediaFourColor.NativeFaceCorners
import Mettapedia.GraphTheory.FourColor.ExactSizedCyclicEdgeCut
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# An induced source five-cycle supplies an actual cyclic five-cut

An original triangular face cannot contain two edges of an induced
five-cycle: its three vertices would give a triangle in that cycle.
Consequently the five dual cut edges form a matching, forcing at least
five vertices and a cycle on each shore. All geometry belongs to the
original source sphere; no counterexample-minimality premise is used.
-/
namespace FourColor.NativeInducedFiveCut

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24CubicFourEdgeConnectedSides
open GoertzelV24RotationSystemPrimalGraphBacking
open GoertzelV24RotationSystemPrimalGeometryTransport NativeTriangularDual

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

private def model : (cycleGraph 5).Walk 0 0 :=
  .cons (show (cycleGraph 5).Adj 0 1 by decide +kernel)
    (.cons (show (cycleGraph 5).Adj 1 2 by decide +kernel)
      (.cons (show (cycleGraph 5).Adj 2 3 by decide +kernel)
        (.cons (show (cycleGraph 5).Adj 3 4 by decide +kernel)
          (.cons (show (cycleGraph 5).Adj 4 0 by decide +kernel) .nil))))

private theorem model_cycle : model.IsCycle := by
  simp [model,SimpleGraph.Walk.isCycle_def,SimpleGraph.Walk.isTrail_def]

private theorem no_triangle : ∀ i j k : Fin 5,
    (cycleGraph 5).Adj i j → (cycleGraph 5).Adj j k →
      (cycleGraph 5).Adj k i → False := by decide +kernel

private theorem step_adj : ∀ i : Fin 5, (cycleGraph 5).Adj i (i+1) := by decide +kernel

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

def walk (C : cycleGraph 5 ↪g G) := model.map C.toHom

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem walk_cycle (C : cycleGraph 5 ↪g G) : (walk C).IsCycle :=
  model_cycle.map C.injective

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem walk_length (C : cycleGraph 5 ↪g G) : (walk C).length = 5 := rfl

def step (C : cycleGraph 5 ↪g G) (i : Fin 5) : G.Dart :=
  ⟨(C i,C (i+1)),C.map_adj_iff.mpr (step_adj i)⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem step_mem (C : cycleGraph 5 ↪g G) (i : Fin 5) :
    (step C i).edge ∈ (walk C).edges := by
  fin_cases i <;> simp [step,walk,model,SimpleGraph.Dart.edge]

def vertices (C : cycleGraph 5 ↪g G) : Finset V := Finset.univ.image C

omit [Fintype V] [DecidableRel G.Adj] in
theorem edge_vertex (C : cycleGraph 5 ↪g G) (e : G.edgeSet)
    (member : e.val ∈ (walk C).edges) (v : V) (inside : v ∈ e.val) :
    v ∈ vertices C := by
  have onWalk := SimpleGraph.Walk.mem_support_of_mem_edges member inside
  rw [walk,SimpleGraph.Walk.support_map] at onWalk
  obtain ⟨i,_,equal⟩ := List.mem_map.mp onWalk
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,equal⟩

variable (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)

local notation "R" => rotation.toRotationSystem
local notation "N" => native rotation sphere
local notation "H" => graph rotation sphere
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

include sphere in
theorem missing_vertex (C : cycleGraph 5 ↪g G) (d : G.Dart) :
    ∃ v ∈ NativeFaceCorners.vertices rotation d, v ∉ vertices C := by
  have first : ((R).phi d).fst = d.snd := (R).vert_rho _
  have second : ((R).phi ((R).phi d)).fst = ((R).phi d).snd := (R).vert_rho _
  have last : ((R).phi ((R).phi d)).snd = d.fst := by
    have step : ((R).phi ((R).phi ((R).phi d))).fst =
        ((R).phi ((R).phi d)).snd := (R).vert_rho _
    rw [EulerianDartGeometry.triangular R (EulerianSphere.ofSimple rotation sphere)] at step
    exact step.symm
  have bc : G.Adj d.snd ((R).phi d).snd := first ▸ ((R).phi d).adj
  have ca : G.Adj ((R).phi d).snd d.fst := by
    have adjacent := ((R).phi ((R).phi d)).adj
    rwa [second,last] at adjacent
  by_contra! all
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (all d.fst (by simp [NativeFaceCorners.vertices]))
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (all d.snd (by simp [NativeFaceCorners.vertices]))
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp
    (all ((R).phi d).snd (by simp [NativeFaceCorners.vertices]))
  apply no_triangle i j k
  · exact C.map_adj_iff.mp (by simpa only [hi,hj] using d.adj)
  · exact C.map_adj_iff.mp (by simpa only [hj,hk] using bc)
  · exact C.map_adj_iff.mp (by simpa only [hk,hi] using ca)

include sphere in
theorem one_edge_per_face (C : cycleGraph 5 ↪g G) (d : G.Dart) (e f : G.edgeSet)
    (he : e.val ∈ (walk C).edges) (hf : f.val ∈ (walk C).edges)
    (ef : e ∈ orbitFaceBoundary R (dartOrbitFace R d))
    (ff : f ∈ orbitFaceBoundary R (dartOrbitFace R d)) : e = f := by
  let face := NativeFaceCorners.vertices rotation d
  let selected := face.filter (· ∈ vertices C)
  obtain ⟨missing,hm,hn⟩ := missing_vertex rotation sphere C d
  have proper : selected ⊂ face := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.filter_subset _ _,?_⟩
    intro same
    have selectedMember : missing ∈ selected := same.symm ▸ (show missing ∈ face from hm)
    exact hn (Finset.mem_filter.mp selectedMember).2
  have faceLe : face.card ≤ 3 := by
    exact (Finset.card_insert_le _ _).trans (by
      have bound := Finset.card_insert_le d.snd ({((R).phi d).snd} : Finset V)
      simpa using Nat.add_le_add_right bound 1)
  have selectedLe : selected.card ≤ 2 := by have := Finset.card_lt_card proper; omega
  have member (edge : G.edgeSet) (onWalk : edge.val ∈ (walk C).edges)
      (onFace : edge ∈ orbitFaceBoundary R (dartOrbitFace R d)) (v : V)
      (inside : v ∈ edge.val) : v ∈ selected :=
    Finset.mem_filter.mpr ⟨NativeFaceCorners.edge_vertex_member rotation sphere
      d edge onFace v inside,edge_vertex C edge onWalk v inside⟩
  let q := GoertzelV24RotationSystemPrimalEdgePresentation.chosenDart R e
  let r := GoertzelV24RotationSystemPrimalEdgePresentation.chosenDart R f
  have qe : q.edge = e.val := congrArg Subtype.val
    (GoertzelV24RotationSystemPrimalEdgePresentation.chosenDart_edgeOf R e)
  have rf : r.edge = f.val := congrArg Subtype.val
    (GoertzelV24RotationSystemPrimalEdgePresentation.chosenDart_edgeOf R f)
  have pair : ({q.fst,q.snd} : Finset V) ⊆ selected := by
    intro v inside
    apply member e he ef v
    rw [← qe]
    rcases Finset.mem_insert.mp inside with eq | eq
    · exact eq.symm ▸ Sym2.mem_mk_left _ _
    · exact (Finset.mem_singleton.mp eq).symm ▸ Sym2.mem_mk_right _ _
  have selectedEq : selected = {q.fst,q.snd} := by
    symm
    apply Finset.eq_of_subset_of_card_le pair
    simpa only [Finset.card_pair q.adj.ne] using selectedLe
  have left := member f hf ff r.fst (rf ▸ Sym2.mem_mk_left _ _)
  have right := member f hf ff r.snd (rf ▸ Sym2.mem_mk_right _ _)
  rw [selectedEq,Finset.mem_insert,Finset.mem_singleton] at left right
  apply Subtype.ext
  rw [← qe,← rf]
  change s(q.fst,q.snd) = s(r.fst,r.snd)
  rcases left with left | left <;> rcases right with right | right
  · exact (r.adj.ne (left.trans right.symm)).elim
  · exact Sym2.eq_iff.mpr (Or.inl ⟨left.symm,right.symm⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨right.symm,left.symm⟩)
  · exact (r.adj.ne (left.trans right.symm)).elim

include sphere in
theorem crossing_matching (low : ∀ v, 3 ≤ G.degree v) (C : cycleGraph 5 ↪g G)
    (side : OrbitFace R → Prop)
    (separates : ∀ d : G.Dart, ((R).edgeOf d).val ∈ (walk C).edges ↔
      (side (dartOrbitFace R d) ∧ ¬ side (dartOrbitFace R d.symm)) ∨
      (side (dartOrbitFace R d.symm) ∧ ¬ side (dartOrbitFace R d)))
    (d e : (H).Dart) (hd : side d.fst ∧ ¬ side d.snd)
    (he : side e.fst ∧ ¬ side e.snd) (same : d.fst = e.fst) :
    (⟨d.edge,d.edge_mem⟩ : (H).edgeSet) = ⟨e.edge,e.edge_mem⟩ := by
  obtain ⟨q,rfl⟩ := (primalDartEquiv N (simple rotation sphere low)).surjective d
  obtain ⟨r,rfl⟩ := (primalDartEquiv N (simple rotation sphere low)).surjective e
  change side (dartOrbitFace R q) ∧ ¬ side (dartOrbitFace R q.symm) at hd
  change side (dartOrbitFace R r) ∧ ¬ side (dartOrbitFace R r.symm) at he
  change dartOrbitFace R q = dartOrbitFace R r at same
  have qEdge := (separates q).mpr (Or.inl hd)
  have rEdge := (separates r).mpr (Or.inl he)
  have equal := one_edge_per_face rotation sphere C q ((R).edgeOf q) ((R).edgeOf r)
    qEdge rEdge (edgeOf_mem_orbitFaceBoundary_dartOrbitFace R q)
    (same.symm ▸ edgeOf_mem_orbitFaceBoundary_dartOrbitFace R r)
  have qBack := graphData_edgeOf_primalDartEquiv_eq_edgeEquiv N
    (simple rotation sphere low) q
  have rBack := graphData_edgeOf_primalDartEquiv_eq_edgeEquiv N
    (simple rotation sphere low) r
  change (⟨(primalDartEquiv N (simple rotation sphere low) q).edge,
    (primalDartEquiv N (simple rotation sphere low) q).edge_mem⟩ : (H).edgeSet) = _ at qBack
  change (⟨(primalDartEquiv N (simple rotation sphere low) r).edge,
    (primalDartEquiv N (simple rotation sphere low) r).edge_mem⟩ : (H).edgeSet) = _ at rBack
  rw [qBack,rBack]
  exact congrArg (GoertzelV24RotationSystemPrimalEdgePresentation.edgeEquiv N
    (simple rotation sphere low)) equal

include sphere in
theorem five_le_side (low : ∀ v, 3 ≤ G.degree v) (C : cycleGraph 5 ↪g G)
    (side : OrbitFace R → Prop) (width : (crossingEdgeFinset H side).card = 5)
    (separates : ∀ d : G.Dart, ((R).edgeOf d).val ∈ (walk C).edges ↔
      (side (dartOrbitFace R d) ∧ ¬ side (dartOrbitFace R d.symm)) ∨
      (side (dartOrbitFace R d.symm) ∧ ¬ side (dartOrbitFace R d))) :
    5 ≤ Nat.card {f // side f} := by
  let vertex : CrossingSideDart H side → {f // side f} := fun d => ⟨d.val.fst,d.property.1⟩
  have injective : Function.Injective vertex := by
    intro d e same
    apply crossingSideDart_edge_injective side
    exact crossing_matching rotation sphere low C side separates d.val e.val
      d.property e.property (congrArg Subtype.val same)
  have bound := Fintype.card_le_of_injective vertex injective
  have count : Fintype.card (CrossingSideDart H side) = 5 := by
    rw [← card_crossingEdgeFinset_eq_card_crossingSideDart,width]
  rw [count] at bound
  simpa only [← Nat.card_eq_fintype_card] using bound

include sphere in
theorem exists_cyclic_cut_of_cyclic_five (low : ∀ v, 3 ≤ G.degree v)
    (cyclic : CyclicallyFiveEdgeConnected (H))
    (C : cycleGraph 5 ↪g G) :
    ∃ cut : ExactSizedCyclicEdgeCut H 5,
      (∀ d : G.Dart, ((R).edgeOf d).val ∈ (walk C).edges ↔
        (cut.side (dartOrbitFace R d) ∧ ¬ cut.side (dartOrbitFace R d.symm)) ∨
        (cut.side (dartOrbitFace R d.symm) ∧ ¬ cut.side (dartOrbitFace R d))) ∧
      5 ≤ Nat.card {f // cut.side f} ∧ 5 ≤ Nat.card {f // ¬ cut.side f} ∧
      ((H).induce {v | cut.side v}).Connected ∧ ((H).induce {f | ¬ cut.side f}).Connected := by
  obtain ⟨side,width,separates,inside,outside⟩ :=
    NativeSphericalCycleCut.exists_cut rotation sphere low (walk C) (walk_cycle C)
  have width₅ : (crossingEdgeFinset H side).card = 5 := width.trans (walk_length C)
  have widthOpp : (crossingEdgeFinset H (fun f => ¬ side f)).card = 5 := by
    rwa [crossingEdgeFinset_compl]
  have separatesOpp (d : G.Dart) : ((R).edgeOf d).val ∈ (walk C).edges ↔
      (¬ side (dartOrbitFace R d) ∧ ¬¬ side (dartOrbitFace R d.symm)) ∨
      (¬ side (dartOrbitFace R d.symm) ∧ ¬¬ side (dartOrbitFace R d)) := by
    rw [separates]
    tauto
  have left := five_le_side rotation sphere low C side width₅ separates
  have right := five_le_side rotation sphere low C _ widthOpp separatesOpp
  have regular : (H).IsRegularOfDegree 3 :=
    (data rotation sphere low).toRotationSystem_isCubic_iff.mp
      (graph_geometry rotation sphere low).spherical.cubic
  have cycles (s : OrbitFace R → Prop) (size : 5 ≤ Nat.card {f // s f})
      (boundary : (crossingEdgeFinset H s).card = 5) : HasCycleOnSide H s := by
    have count := card_crossingEdgeFinset_eq_card_crossingSideDart (G := H) s
    apply CyclicFiveBoundary.hasCycle_of_boundary_card_lt_card_add_two
      (fun v => (SimpleGraph.degree_instance_independent v _ _).trans (regular v)) s
    · apply Fintype.card_pos_iff.mp
      simp only [← Nat.card_eq_fintype_card]
      omega
    · simp only [← Nat.card_eq_fintype_card] at count ⊢
      rw [← count,boundary]
      omega
  let cut : ExactSizedCyclicEdgeCut H 5 := {
    edgeCut := crossingEdgeFinset H side
    side := side
    hcut_eq := mem_crossingEdgeFinset_iff side
    hcard_eq := width₅
    hinside_cycle := cycles side left width₅
    houtside_cycle := cycles _ right widthOpp }
  have paths := induce_both_sides_connected_of_exactSized
    (NativeTriangularDual.connected rotation sphere) cyclic cut
  exact ⟨cut,separates,left,right,paths⟩

include sphere in
theorem exists_cyclic_cut (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (C : cycleGraph 5 ↪g G) :
    ∃ cut : ExactSizedCyclicEdgeCut H 5,
      (∀ d : G.Dart, ((R).edgeOf d).val ∈ (walk C).edges ↔
        (cut.side (dartOrbitFace R d) ∧ ¬ cut.side (dartOrbitFace R d.symm)) ∨
        (cut.side (dartOrbitFace R d.symm) ∧ ¬ cut.side (dartOrbitFace R d))) ∧
      5 ≤ Nat.card {f // cut.side f} ∧ 5 ≤ Nat.card {f // ¬ cut.side f} ∧
      ((H).induce {v | cut.side v}).Connected ∧ ((H).induce {f | ¬ cut.side f}).Connected :=
  exists_cyclic_cut_of_cyclic_five rotation sphere (NativeFiveSixDual.low degrees)
    (NativeFiveSixDual.cyclic_five rotation sphere degrees) C

end
end FourColor.NativeInducedFiveCut
