import MettapediaFourColor.SourceBoundaryCycles
import MettapediaFourColor.SourceCycleFaceFilling

/-!
# Connected facial shores force one complete source boundary cycle

Unique exits first supply actual cycles. A spherical face potential for
one such cycle is constant on each connected facial shore. Crossing one
boundary edge distinguishes the two constants, so every frontier edge
lies on that same cycle. No contour or boundary order is an input.
-/
namespace FourColor.SourceBoundaryContour

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24WalkFaceParityCut

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (faces : Finset (OrbitFace rotation.toRotationSystem))

local notation "R" => rotation.toRotationSystem
local notation "H" => NativeTriangularDual.graph rotation sphere
local notation "B" => SourceFaceFrontier.exits rotation faces

include sphere in
theorem constant_on_shore {A : Type} (observe : OrbitFace R → A)
    (region : Set (OrbitFace R)) (connected : ((H).induce region).Preconnected)
    (across : ∀ d : G.Dart, dartOrbitFace R d ∈ region → dartOrbitFace R d.symm ∈ region →
      observe (dartOrbitFace R d) = observe (dartOrbitFace R d.symm))
    (f g : OrbitFace R) (first : f ∈ region) (second : g ∈ region) : observe f = observe g := by
  have route (a b : region) (reachable : ((H).induce region).Reachable a b) :
      observe a.val = observe b.val := by
    have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp reachable
    clear reachable
    induction path with
    | refl => rfl
    | @tail b c _ edge ih =>
      obtain ⟨d,left,right⟩ := edge
      change dartOrbitFace R d = b.val at left
      change dartOrbitFace R d.symm = c.val at right
      have atLeft : dartOrbitFace R d ∈ region := by rw [left]; exact b.property
      have atRight : dartOrbitFace R d.symm ∈ region := by rw [right]; exact c.property
      have step := across d atLeft atRight
      rw [left,right] at step
      exact ih.trans step
  exact route ⟨f,first⟩ ⟨g,second⟩ (connected _ _)

include sphere in
theorem supplied
    (outUnique : Set.InjOn (fun d : G.Dart => d.fst) B)
    (inUnique : Set.InjOn (fun d : G.Dart => d.snd) B)
    (inside : ((H).induce (faces : Set _)).Connected)
    (outside : ((H).induce {f | f ∉ faces}).Connected)
    (positive : (SourceFaceFrontier.exits rotation faces).Nonempty) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧
      ∀ d : G.Dart, d.edge ∈ p.edges ↔ d ∈ B ∨ d.symm ∈ B := by
  obtain ⟨d,member⟩ := positive
  have edge : (SourceBoundaryCycles.graph rotation faces).Adj d.fst d.snd :=
    (SourceBoundaryCycles.edge_mem rotation faces d).mpr (Or.inl member)
  have cyclic := SourceBoundaryCycles.isCycles rotation faces outUnique inUnique
  obtain ⟨v,p,cycle,initial⟩ := SimpleGraph.adj_and_reachable_delete_edges_iff_exists_cycle.mp
    ⟨edge,cyclic.reachable_deleteEdges edge⟩
  let walk := p.mapLe (SourceBoundaryCycles.backing rotation faces)
  have cycle' : walk.IsCycle := cycle.mapLe _
  have frontier (e : G.Dart) (onCycle : e.edge ∈ walk.edges) : e ∈ B ∨ e.symm ∈ B := by
    have original : e.edge ∈ p.edges := by
      simpa only [walk,SimpleGraph.Walk.edges_mapLe_eq_edges] using onCycle
    exact (SourceBoundaryCycles.edge_mem rotation faces e).mp (p.adj_of_mem_edges original)
  obtain ⟨labels,_,boundary⟩ :=
    exists_orbitFaceLabeling_ne_alpha_iff_mem_edges_of_isTrail rotation
      (JointWheelCarrierPlanar.face_dual_connected rotation sphere)
      sphere.connected sphere.euler walk cycle'.isTrail
  have boundary' (e : G.Dart) : labels (dartOrbitFace R e) ≠
      labels (dartOrbitFace R e.symm) ↔ e.edge ∈ walk.edges := boundary e
  have sameInside := constant_on_shore rotation sphere labels (faces : Set _) inside.preconnected
    (by
      intro e left right
      apply not_ne_iff.mp
      intro different
      rcases frontier e ((boundary' e).mp different) with forward | reverse
      · exact (Finset.mem_filter.mp forward).2.2 right
      · have absent := (Finset.mem_filter.mp reverse).2.2
        change dartOrbitFace R e ∈ faces at left
        exact absent (by simpa only [SimpleGraph.Dart.symm_symm] using left))
  have sameOutside := constant_on_shore rotation sphere labels {f | f ∉ faces}
    outside.preconnected (by
      intro e left right
      apply not_ne_iff.mp
      intro different
      rcases frontier e ((boundary' e).mp different) with forward | reverse
      · exact left (Finset.mem_filter.mp forward).2.1
      · exact right (Finset.mem_filter.mp reverse).2.1)
  have first := (Finset.mem_filter.mp member).2.1
  have second := (Finset.mem_filter.mp member).2.2
  have initial' : d.edge ∈ walk.edges := by
    simpa only [walk,SimpleGraph.Walk.edges_mapLe_eq_edges,SimpleGraph.Dart.edge] using initial
  have different := (boundary' d).mpr initial'
  have all (e : G.Dart) (selected : e ∈ B) : e.edge ∈ walk.edges := by
    apply (boundary' e).mp
    have left := sameInside _ _ (Finset.mem_filter.mp selected).2.1 first
    have right := sameOutside _ _ (Finset.mem_filter.mp selected).2.2 second
    rwa [left,right]
  refine ⟨v,walk,cycle',?_⟩
  intro e
  constructor
  · exact frontier e
  · rintro (selected | reversed)
    · exact all e selected
    · simpa only [SimpleGraph.Dart.edge_symm] using all e.symm reversed

end
end FourColor.SourceBoundaryContour
