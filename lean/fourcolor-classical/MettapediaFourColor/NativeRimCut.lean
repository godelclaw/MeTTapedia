import MettapediaFourColor.NativeOctavalentCutBalance
import MettapediaFourColor.NativeFourCycleChord
import MettapediaFourColor.EvenWheelBoundaryReading

/-!
# A minimum cyclic cut must leave the first ring

At a vertex touched by a minimum cut, two different incident edges cross.
They cannot form a facial corner, since then their dual edges have a
common endpoint. In particular a cut through the hub of a chordless
wheel must continue from its rim to an exterior vertex.
-/
namespace FourColor.NativeRimCut

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24TwoEdgeCutMinimality GoertzelV24OrbitFaceTwoSided
open GoertzelV24ComplementaryRegionBoundaryOrder GoertzelV24DeletedRegionRotationSplice
open GoertzelV24RotationSystemPrimalGraphBacking GoertzelV24DeletedEdgeTrail
open NativeTriangularDual ExceptionalCoreOrientation

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rot : Data G)
  (sph : SphericalSixStarSupply.Sphere G rot) (low : ∀ v, 3 ≤ G.degree v)

local notation "R" => rot.toRotationSystem
local notation "H" => graph rot sph
local notation "D" => data rot sph low
local notation "S" => Data.toRotationSystem (graph rot sph) (data rot sph low)
local notation "L" => NativeDualFaceVertices.faces rot sph low
local notation "P" => primalDartEquiv (native rot sph) (simple rot sph low)
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

variable (cut : SmallCyclicEdgeCut (graph rot sph))
  (least : ∀ other : SmallCyclicEdgeCut (graph rot sph), cut.edgeCut.card ≤ other.edgeCut.card)

def dualEdge (d : G.Dart) : (H).edgeSet :=
  ⟨((P) d).edge, ((P) d).edge_mem⟩

def Cross (x y : V) : Prop :=
  ∃ e : G.Adj x y, dualEdge rot sph low ⟨(x,y),e⟩ ∈ cut.edgeCut

theorem flip {x y : V} (h : Cross rot sph low cut x y) :
    Cross rot sph low cut y x := by
  obtain ⟨e,he⟩ := h
  refine ⟨e.symm,?_⟩
  let d : G.Dart := ⟨(x,y),e⟩
  have eq : dualEdge rot sph low d.symm = dualEdge rot sph low d := by
    apply Subtype.ext
    exact SimpleGraph.Dart.edge_symm ((P) d)
  exact eq.symm ▸ (show dualEdge rot sph low d ∈ cut.edgeCut from he)

include least in
theorem no_corner {x y z : V} (xy : Cross rot sph low cut x y)
    (xz : Cross rot sph low cut x z) (ne : y ≠ z) (corner : Corner rot x y z) : False := by
  obtain ⟨e,he⟩ := xy
  obtain ⟨f,hf⟩ := xz
  let a : G.Dart := ⟨(x,y),e⟩
  let b : G.Dart := ⟨(x,z),f⟩
  obtain ⟨_,_,turn⟩ := corner
  have step : (R).phi a.symm = b := turn
  have common : ((P) a).snd = ((P) b).fst := by
    change dartOrbitFace R a.symm = dartOrbitFace R b
    rw [← step,dartOrbitFace_phi_eq]
  have cubic :=
    GoertzelV24SimpleGraphTaitBridge.incidentEdgeFinset_card_eq_three_of_toRotationSystem_isCubic
      (D) (graph_geometry rot sph low).spherical.cubic
  have eq := CyclicMinimumMatching.endpoint_unique cubic cut least ((P) a).snd he hf
    (by change dualEdge rot sph low a ∈ incidentEdgeFinset (H) (((P) a).snd)
        simp [dualEdge,incidentEdgeFinset,SimpleGraph.Dart.edge])
    (by change dualEdge rot sph low b ∈ incidentEdgeFinset (H) (((P) a).snd)
        rw [common]
        simp [dualEdge,incidentEdgeFinset,SimpleGraph.Dart.edge])
  have same : ((P) a).edge = ((P) b).edge := congrArg Subtype.val eq
  rcases (SimpleGraph.dart_edge_eq_iff _ _).mp same with forward | back
  · exact ne (congrArg (fun d : G.Dart => d.snd) ((P).injective forward))
  · have reversed : (P) a = (P) b.symm := back
    exact e.ne (congrArg (fun d : G.Dart => d.snd) ((P).injective reversed)).symm

local notation "touch" => CyclicCutFaceBudget.faces (D) cut

theorem read (f : OrbitFace (S)) (d : (S).D)
    (member : d ∈ orbitFaceSideTransitionDarts (S)
      (deletedRegionKeep (CyclicCutFaceBudget.deleted cut)) f) :
    let g := dartOrbitFace (S) ((S).alpha d)
    g ∈ touch ∧ G.Adj (L f) (L g) ∧ Cross rot sph low cut (L f) (L g) := by
  obtain ⟨onFace,different⟩ := (mem_orbitFaceSideTransitionDarts_iff (S) _ _ _).mp member
  rw [(S).vert_phi_eq_vert_alpha] at different
  refine ⟨?_,?_,?_⟩
  · apply (mem_cutSideTransitionFaces_iff (S) _ _).mpr
    refine ⟨(S).alpha d,(mem_orbitFaceSideTransitionDarts_iff (S) _ _ _).mpr ⟨rfl,?_⟩⟩
    simpa only [(S).vert_phi_eq_vert_alpha,(S).alpha_involutive] using Ne.symm different
  · rw [← onFace]
    exact NativeDualFaceVertices.adjacent rot sph low d
  · rw [← onFace,NativeDualFaceVertices.value,NativeDualFaceVertices.opposite_value]
    refine ⟨((P).symm d).adj,?_⟩
    change (⟨((P) ((P).symm d)).edge,((P) ((P).symm d)).edge_mem⟩ : (H).edgeSet) ∈ cut.edgeCut
    simp only [Equiv.apply_symm_apply]
    apply (NativeDualCyclicThree.dart_crosses_iff rot sph cut d).mpr
    have keep : deletedRegionKeep (CyclicCutFaceBudget.deleted cut) = (fun v => ¬ cut.side v) := by
      funext v
      apply propext
      simp [deletedRegionKeep,CyclicCutFaceBudget.deleted]
    rw [keep] at different
    change (¬ cut.side d.fst) ≠ (¬ cut.side d.snd) at different
    by_cases h : cut.side d.fst <;> by_cases k : cut.side d.snd <;>
      simp [h,k] at different ⊢

include least in
theorem next (f : OrbitFace (S)) (hf : f ∈ touch) (avoid : V) :
    ∃ g ∈ touch, L g ≠ avoid ∧ G.Adj (L f) (L g) ∧ Cross rot sph low cut (L f) (L g) := by
  have geometry := graph_geometry rot sph low
  have two := GoertzelV24BridgelessFaceTwoSided.orbitFacesTwoSided_of_edgeBridgeFree
    (S) geometry.spherical geometry.primalConnected geometry.vertexRotationCyclic
    geometry.edgeBridgeFree
  have shores := NativeCubicMinimumShore.shore_paths (D) geometry
    (NativeDualCyclicThree.cyclic_three rot sph low) cut least
  have crossing := CyclicCutFaceBudget.face_crossings (D) geometry two cut shores.1 shores.2.1 f hf
  obtain ⟨a,ha,b,hb,diff⟩ := Finset.one_lt_card.mp (show 1 <
    (orbitFaceSideTransitionDarts (S)
      (deletedRegionKeep (CyclicCutFaceBudget.deleted cut)) f).card by rw [crossing]; decide)
  obtain ⟨ia,ea,ca⟩ := read rot sph low cut f a ha
  obtain ⟨ib,eb,cb⟩ := read rot sph low cut f b hb
  by_cases same : L (dartOrbitFace (S) ((S).alpha a)) = avoid
  · refine ⟨_,ib,?_,eb,cb⟩
    intro also
    apply diff
    exact NativeDualFaceVertices.opposite_injective rot sph low f
      ((mem_orbitFaceSideTransitionDarts_iff (S) _ _ _).mp ha).1
      ((mem_orbitFaceSideTransitionDarts_iff (S) _ _ _).mp hb).1 (same.trans also.symm)
  exact ⟨_,ia,same,ea,ca⟩

include least in
/-- Two steps of the cut give a genuine path from a centre past its rim. -/
theorem escape (c : V) (here : (L).symm c ∈ touch)
    (facial : ∀ a b, G.Adj c a → G.Adj c b → G.Adj a b →
      Corner rot c a b ∨ Corner rot c b a) :
    ∃ f ∈ touch, ∃ g ∈ touch,
      G.Adj c (L f) ∧ G.Adj (L f) (L g) ∧ L g ≠ c ∧ ¬ G.Adj c (L g) := by
  obtain ⟨f,hf,_,cf,e⟩ := next rot sph low cut least _ here c
  rw [(L).apply_symm_apply] at cf e
  obtain ⟨g,hg,gc,fg,d⟩ := next rot sph low cut least f hf c
  have tri := fun a => EulerianDartGeometry.triangular (R) (EulerianSphere.ofSimple rot sph) a
  refine ⟨f,hf,g,hg,cf,fg,gc,?_⟩
  intro cg
  have rev := flip rot sph low cut e
  rcases facial _ _ cf cg fg with left | right
  · exact no_corner rot sph low cut least d rev gc (left.rotate rot tri)
  · exact no_corner rot sph low cut least rev d gc.symm ((right.rotate rot tri).rotate rot tri)

/-- If all vertices at distance two are fives, every cut touching
the seven has the compensating unit of curvature it needs. -/
theorem heptagonal (c : V) (seven : G.degree c = 7)
    (profile : ∀ v, v ≠ c → G.degree v = 5 ∨ G.degree v = 6)
    (facial : ∀ a b, G.Adj c a → G.Adj c b → G.Adj a b →
      Corner rot c a b ∨ Corner rot c b a)
    (outer : ∀ a b, G.Adj c a → G.Adj a b → b ≠ c → ¬ G.Adj c b → G.degree b = 5) :
    CyclicallyFiveEdgeConnected (H) := by
  have minDeg (x : V) : 5 ≤ G.degree x := by
    by_cases h : x = c
    · rw [h,seven]; decide
    · rcases profile x h with a|a <;> omega
  let low : ∀ v, 3 ≤ G.degree v := fun v => (by decide : 3 ≤ 5).trans (minDeg v)
  have geometry := graph_geometry rot sph low
  have three := NativeDualCyclicThree.cyclic_three rot sph low
  apply NativeCubicBalancedCuts.cyclic_five (data rot sph low) geometry three
  · intro d
    obtain ⟨v,rfl⟩ :=
      (primalDartEquiv (native rot sph) (simple rot sph low)).surjective d
    rw [graph_face_period]
    exact minDeg _
  intro cut least
  have shores := NativeCubicMinimumShore.shore_paths (data rot sph low) geometry three cut least
  have two := GoertzelV24BridgelessFaceTwoSided.orbitFacesTwoSided_of_edgeBridgeFree
    (data rot sph low).toRotationSystem geometry.spherical geometry.primalConnected
    geometry.vertexRotationCyclic geometry.edgeBridgeFree
  have count := CyclicCutFaceBudget.face_count (data rot sph low) geometry two
    cut shores.1 shores.2.1
  let labels := NativeDualFaceVertices.faces rot sph low
  let A := CyclicCutFaceBudget.faces (data rot sph low) cut
  let C := labels.symm c
  let cost := fun f => G.degree (labels f) - 2
  have atC : labels C = c := labels.apply_symm_apply _
  have bound (X : Finset _) (away : C ∉ X) : (∑ f ∈ X, cost f) ≤ 4 * X.card := by
    calc
      _ ≤ ∑ _ ∈ X, 4 := by
        apply Finset.sum_le_sum
        intro f hf
        have ne : labels f ≠ c := fun eq => away ((labels.injective (eq.trans atC.symm)) ▸ hf)
        dsimp only [cost]
        rcases profile _ ne with a | a <;> omega
      _ = _ := by simp [Nat.mul_comm]
  simp_rw [NativeDualFaceVertices.length rot sph low]
  rw [← count]
  change (∑ f ∈ A, cost f) ≤ 4 * A.card
  by_cases here : C ∈ A
  · obtain ⟨_,_,g,hg,ca,ag,ne,gap⟩ := escape rot sph low cut least c here facial
    have gc : g ≠ C := fun eq => ne ((congrArg labels eq).trans atC)
    have five : G.degree (labels g) = 5 := outer _ _ ca ag ne gap
    have gm : g ∈ A.erase C := Finset.mem_erase.mpr ⟨gc,hg⟩
    have rest := bound ((A.erase C).erase g) (by simp)
    have s := Finset.sum_erase_add A cost here
    have t := Finset.sum_erase_add (A.erase C) cost gm
    have u := Finset.card_erase_add_one here
    have v := Finset.card_erase_add_one gm
    rw [show cost C = 5 by dsimp only [cost]; rw [atC,seven]] at s
    rw [show cost g = 3 by simp [cost,five]] at t
    omega
  · exact bound A here

end
end FourColor.NativeRimCut
