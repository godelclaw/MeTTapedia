import MettapediaFourColor.FiveRimOuterGeometry
import MettapediaFourColor.AntiprismColouring
import MettapediaFourColor.SourceCollapsedRegionAccount

/-!
# A tight all-five annulus recognizes a capped antiprism

The actual hub and its all-five rim give a second chordless rim. If just
one vertex lies beyond the annulus, every outer vertex must have an edge
to it to reach minimum degree five. These two cycles and the two poles
give the entire graph, by the spherical edge count. The uniform capped
antiprism law then supplies a complete colouring.
-/
namespace FourColor.FiveRimAntiprismRecognition

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap ExceptionalCoreOrientation EulerianSphere
open EvenWheelBoundaryReading (Index)
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  (d : G.Dart) {n : ℕ} (arity : G.degree d.fst = n + 5)
  (five : ∀ i : Index n, G.degree (PuncturedStarReturns.rim rotation d i) = 5)

omit [DecidableEq V] in
include degrees in
private theorem lower (v : V) : 5 ≤ G.degree v := by
  rcases degrees v with five | six <;> omega

local notation "tri" => (EulerianDartGeometry.triangular rotation.toRotationSystem
  (EulerianSphere.ofSimple rotation sphere))
local notation "A" => PuncturedStarReturns.rim rotation d (n := n)
local notation "B" => FiveRimAnnulus.boundary rotation d sphere.cyclic arity tri
local notation "K" => FiniteAntiprism.graph n

include rotation sphere d arity in
private def chart (w : V) : AntiprismDarts.Vertex (Index n) → V
  | .inl (false,i) => A i
  | .inl (true,i) => B i
  | .inr false => d.fst
  | .inr true => w

include five degrees in
private theorem injective (w : V) (hub : w ≠ d.fst) (rim : ∀ i, w ≠ A i)
    (outer : ∀ i, w ≠ B i) : Function.Injective (chart rotation sphere d arity w) := by
  have first := WheelNeighborhood.neighbor_injective rotation d sphere.cyclic arity (by omega)
  have last := FiveRimAnnulus.boundary_injective rotation d sphere.cyclic arity tri
    five sphere (lower degrees) (fun v _ => degrees v)
  have apart := FiveRimAnnulus.boundary_ne_rim rotation d sphere.cyclic arity tri
    five sphere (lower degrees)
  have atHub := FiveRimAnnulus.boundary_ne_hub rotation d sphere.cyclic arity tri five
  have offHub (i : Index n) : A i ≠ d.fst :=
    (WheelNeighborhood.adjacent rotation d i).ne.symm
  intro x y same
  rcases x with ⟨b,i⟩ | b <;> rcases y with ⟨c,j⟩ | c <;>
    cases b <;> cases c <;> simp only [chart] at same
  all_goals first
    | rfl
    | exact congrArg (fun k => Sum.inl (false,k)) (first same)
    | exact congrArg (fun k => Sum.inl (true,k)) (last same)
    | exact (apart _ _ same).elim
    | exact (apart _ _ same.symm).elim
    | exact (atHub _ same).elim
    | exact (atHub _ same.symm).elim
    | exact (offHub _ same).elim
    | exact (offHub _ same.symm).elim
    | exact (rim _ same).elim
    | exact (rim _ same.symm).elim
    | exact (outer _ same).elim
    | exact (outer _ same.symm).elim
    | exact (hub same).elim
    | exact (hub same.symm).elim

include five degrees in
private theorem opposite_edges (w : V) (cover : Function.Surjective (chart rotation sphere
    d arity w)) (i : Index n) : G.Adj (B i) w := by
  by_contra missing
  have subset : G.neighborFinset (B i) ⊆ ({A i,A (i+1),B (i-1),B (i+1)} : Finset V) := by
    intro v member
    have adj := (G.mem_neighborFinset _ _).mp member
    obtain ⟨index,rfl⟩ := cover v
    rcases index with ⟨flag,j⟩ | flag
    · cases flag
      · change G.Adj (B i) (A j) at adj
        rcases (FiveRimOuterReturns.rim_incidence rotation d sphere.cyclic arity tri
          five sphere (lower degrees) (fun v _ => degrees v) i j).mp adj with eq | eq
        · simp only [chart,eq,Finset.mem_insert,true_or]
        · simp only [chart,eq,Finset.mem_insert,true_or,or_true]
      · change G.Adj (B i) (B j) at adj
        have edge := (FiveRimOuterGeometry.boundary_adj rotation d sphere.cyclic arity tri
          five sphere (lower degrees) (fun v _ => degrees v) i j).mp adj
        rcases cycleGraph_adj.mp edge with before | after
        · have eq : j = i - 1 := by
            apply eq_sub_iff_add_eq.mpr
            simpa only [add_comm] using (sub_eq_iff_eq_add.mp before).symm
          simp only [chart,eq,Finset.mem_insert,true_or,or_true]
        · have eq : j = i + 1 := by
            simpa only [add_comm] using sub_eq_iff_eq_add.mp after
          simp only [chart,eq,Finset.mem_insert,Finset.mem_singleton,or_true]
    · cases flag
      · have edge : G.Adj d.fst (B i) := adj.symm
        obtain ⟨j,same⟩ := WheelNeighborhood.covers rotation d sphere.cyclic arity edge
        exact (FiveRimAnnulus.boundary_ne_rim rotation d sphere.cyclic arity tri five sphere
          (lower degrees) i j same.symm).elim
      · exact (missing adj).elim
  have cap := (Finset.card_le_card subset).trans <|
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ <|
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))
  rw [G.card_neighborFinset_eq_degree] at cap
  have high := lower degrees (B i)
  omega

include five degrees in
private theorem edge_map (w : V) (opposite : ∀ i : Index n, G.Adj (B i) w)
    {x y : AntiprismDarts.Vertex (Index n)} (edge : (K).Adj x y) :
    G.Adj (chart rotation sphere d arity w x) (chart rotation sphere d arity w y) := by
  have rim (i : Index n) : G.Adj (A i) (A (i + 1)) :=
    (Corner.rotate rotation tri (EvenWheelBoundaryReading.hub_corner rotation d sphere.cyclic
      arity i)).1
  have band (i : Index n) : G.Adj (B i) (B (i + 1)) := by
    have adjacent := (FiveRimAnnulus.outer_last rotation d sphere.cyclic arity tri five (i + 1)).2.1
    exact (by simpa only [add_sub_cancel_right] using adjacent.symm)
  have contact := FiveRimOuterReturns.rim_incidence rotation d sphere.cyclic arity tri
    five sphere (lower degrees) (fun v _ => degrees v)
  obtain ⟨⟨kind,i⟩,rfl,rfl⟩ := edge
  have forward : FiniteAntiprism.cycle n i = i + 1 := finRotate_apply i
  change G.Adj
    (chart rotation sphere d arity w (AntiprismDarts.source (FiniteAntiprism.cycle n) (kind,i)))
    (chart rotation sphere d arity w
      (AntiprismDarts.source (FiniteAntiprism.cycle n) (AntiprismDarts.flip (kind,i))))
  fin_cases kind <;> dsimp [AntiprismDarts.source,AntiprismDarts.flip,chart] <;> try rw [forward]
  · exact WheelNeighborhood.adjacent rotation d i
  · exact (WheelNeighborhood.adjacent rotation d i).symm
  · exact (opposite i).symm
  · exact opposite i
  · exact rim i
  · exact (rim i).symm
  · exact band i
  · exact (band i).symm
  · exact ((contact i i).mpr (Or.inl rfl)).symm
  · exact (contact i i).mpr (Or.inl rfl)
  · exact ((contact i (i + 1)).mpr (Or.inr rfl)).symm
  · exact (contact i (i + 1)).mpr (Or.inr rfl)

include five degrees in
/-- A common opposite neighbour gives an actual copy of the entire
capped antiprism, without assuming any bound on the ambient vertex count. -/
theorem copy_of_pole (w : V) (pole : ∀ i : Index n, G.Adj w (B i)) :
    ∃ f : K →g G, Function.Injective f := by
  have hub : w ≠ d.fst := by
    intro eq
    have adj := pole 0
    rw [eq] at adj
    obtain ⟨j,same⟩ := WheelNeighborhood.covers rotation d sphere.cyclic arity adj
    exact FiveRimAnnulus.boundary_ne_rim rotation d sphere.cyclic arity tri five sphere
      (lower degrees) 0 j same.symm
  have rim (j : Index n) : w ≠ A j := by
    intro eq
    have adj := (pole (j + 1)).symm
    rw [eq] at adj
    have hit := (FiveRimOuterReturns.rim_incidence rotation d sphere.cyclic arity tri
      five sphere (lower degrees) (fun v _ => degrees v) (j + 1) j).mp adj
    have first := FiniteAntiprism.no_fixed n j
    have second := FiniteAntiprism.no_two n j
    simp only [FiniteAntiprism.cycle,finRotate_apply] at first second
    exact hit.elim (fun h => first h.symm) (fun h => second h.symm)
  exact ⟨⟨chart rotation sphere d arity w,fun {_ _} e =>
    edge_map rotation sphere degrees d arity five w (fun i => (pole i).symm) e⟩,
    injective rotation sphere degrees d arity five w hub rim (fun i => (pole i).ne)⟩

include sphere arity five degrees in
theorem colourable (tight : Fintype.card V = 2 * n + 12) : G.Colorable 4 := by
  let frame := insert d.fst ((Finset.univ.image A) ∪ (Finset.univ.image B))
  have cap : frame.card ≤ 2 * n + 11 := by
    have first := Finset.card_image_le (s := Finset.univ) (f := A)
    have last := Finset.card_image_le (s := Finset.univ) (f := B)
    have sum := Finset.card_union_le (Finset.univ.image A) (Finset.univ.image B)
    have extra := Finset.card_insert_le (s := (Finset.univ.image A) ∪ (Finset.univ.image B)) d.fst
    simp only [Finset.card_univ,Fintype.card_fin] at first last
    change frame.card ≤ _ at extra
    omega
  obtain ⟨w,off⟩ : ∃ v, v ∉ frame := by
    by_contra! none
    rw [Finset.eq_univ_of_forall none,Finset.card_univ,tight] at cap
    omega
  have hub : w ≠ d.fst := fun eq => off (eq.symm ▸ Finset.mem_insert_self _ _)
  have rim (i : Index n) : w ≠ A i := fun eq => off (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq.symm⟩)))
  have outer (i : Index n) : w ≠ B i := fun eq => off (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq.symm⟩)))
  let e := Equiv.ofBijective (chart rotation sphere d arity w)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨injective rotation sphere degrees d arity five w hub rim outer,
        (FiniteAntiprism.vertices n).trans tight.symm⟩)
  have opposite := opposite_edges rotation sphere degrees d arity five w e.surjective
  let H := (K).map e
  have sub : H ≤ G := by
    intro a b adj
    obtain ⟨_,x,y,edge,rfl,rfl⟩ := adj
    exact edge_map rotation sphere degrees d arity five w opposite edge
  let iso := SimpleGraph.Iso.map e (K)
  have count := SourceCollapsedRegionAccount.sphere_edges rotation sphere
  have model := SourceCollapsedRegionAccount.sphere_edges (FiniteAntiprism.rotation n)
    (FiniteAntiprism.sphere n)
  simp only [Nat.card_eq_fintype_card,FiniteAntiprism.vertices,tight] at count model
  have equal : H.edgeFinset.card = G.edgeFinset.card := by
    rw [SimpleGraph.edgeFinset_card,SimpleGraph.edgeFinset_card]
    have same : Fintype.card (K).edgeSet = Fintype.card H.edgeSet :=
      Fintype.card_congr iso.mapEdgeSet
    rw [← same]
    exact Nat.add_right_cancel (model.trans count.symm)
  have hG : H = G := SimpleGraph.edgeFinset_inj.mp
    (Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_subset_edgeFinset.mpr sub) equal.ge)
  let C := (FiniteAntiprism.all_four_colourable n).some
  rw [← hG]
  exact ⟨.mk (fun v => C (iso.symm v))
    (fun adj => C.valid (iso.symm.map_rel_iff.mpr adj))⟩

end
end FourColor.FiveRimAntiprismRecognition
