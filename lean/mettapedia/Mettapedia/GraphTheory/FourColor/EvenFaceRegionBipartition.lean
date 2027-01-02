import Mettapedia.GraphTheory.FourColor.NestedKempeRegionExchange
import Mettapedia.GraphTheory.FourColor.AlternatingFaceRegionParity
import Mettapedia.GraphTheory.FourColor.GoertzelV24WalkFaceParityCut
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-! # Bipartiteness supplied by an even-faced region

A subgraph stays in the edge shore of a spherical facial region. If the
complementary facial graph is connected and every selected facial walk has
even length, every closed subgraph walk has even length. A normalized binary
face potential proves the claim, counting repeated edge traversals and
facial dart multiplicities. No colouring or successful repair is assumed.
-/

open SimpleGraph
namespace Mettapedia.GraphTheory.FourColor.EvenFaceRegionBipartition
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24OrbitFaceParityBoundary
open GoertzelV24PrimalCycleSpace GoertzelV24WalkCycleParity
open GoertzelV24KauffmanFacePotential GoertzelV24KauffmanZeroFaceParity
open SimpleGraphDartRotation PhysicalForkCodeFaces PhysicalForkCodeCut FaceRegionDegree FaceRegionBoundary

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj]

theorem walk_parity_sum {u v : V} (walk : G.Walk u v) :
    (∑ e : G.edgeSet, walkEdgeParity walk e) = (walk.length : F2) := by
  induction walk with
  | nil => simp [walkEdgeParity]
  | cons h tail ih =>
    rw [walkEdgeParity_cons]
    simp [Finset.sum_add_distrib,ih,add_comm]

variable (data : Data G)
    (dual : (interiorDualGraph (orbitFaceBoundary data.toRotationSystem)
      (Finset.univ : Finset (OrbitFace data.toRotationSystem))).Connected)
    (connected : G.Connected)
    (euler : (Fintype.card V : Int) - Fintype.card G.edgeSet +
      Fintype.card (OrbitFace data.toRotationSystem) = 2)
    (A : Finset (OrbitFace data.toRotationSystem))
    (outside : ((RotationFaceDual.graph data.toRotationSystem).induce {f | f ∉ A}).Connected)
    (evenFaces : ∀ f ∈ A, Even (orbitFaceDarts data.toRotationSystem f).card)
    (incl : H ≤ G)
    (carrier : ∀ {x y} (h : H.Adj x y),
      (⟨s(x,y),incl h⟩ : G.edgeSet) ∈ edges data.toRotationSystem A)

include dual connected euler outside evenFaces carrier

theorem all_closed_walks_even (u : V) (walk : H.Walk u u) : Even walk.length := by
  let RS := data.toRotationSystem
  let full := walk.mapLe incl
  let chain := walkEdgeParity full
  obtain ⟨labels,hlabels⟩ := GoertzelV24WalkFaceParityCut.exists_orbitFaceLabeling_eq_walkEdgeParity
    data dual connected euler full
  obtain ⟨base⟩ := outside.nonempty
  let normalized : OrbitFace RS → F2 := fun f => labels f + labels base.val
  have normBoundary : orbitFaceParityBoundaryLinearMap RS normalized = chain := by
    have zero : orbitFaceParityBoundaryLinearMap RS (fun _ => labels base.val) = 0 := by
      apply LinearMap.mem_ker.mp
      exact (mem_ker_orbitFaceParityBoundaryLinearMap_iff_constant RS dual _).mpr (fun _ _ => rfl)
    change orbitFaceParityBoundaryLinearMap RS (labels + (fun _ => labels base.val)) = _
    rw [LinearMap.map_add,hlabels,zero,add_zero]
  let B := Finset.univ.filter (fun f => normalized f ≠ 0)
  have indicator : faceSetIndicator data B = normalized := by
    funext f
    have binary : ∀ x : F2, x = 0 ∨ x = 1 := by decide +kernel
    rcases binary (normalized f) with h | h <;> simp [faceSetIndicator,B,h]
  have baseOutside : base.val ∉ B := by
    simp [B,normalized,zmod2_add_self]
  have boundary : ∀ d, RS.edgeOf d ∈ {e | chain e ≠ 0} ↔ NestedKempeRegionExchange.Separates RS B d := by
    intro d
    change chain (RS.edgeOf d) ≠ 0 ↔ _
    rw [← normBoundary,← indicator,orbitFaceParityBoundaryLinearMap_apply_edgeOf]
    by_cases left : dartOrbitFace RS d ∈ B <;>
      by_cases right : dartOrbitFace RS (RS.alpha d) ∈ B <;>
      simp [faceSetIndicator,NestedKempeRegionExchange.Separates,left,right]
  have contained : ∀ e ∈ {e | chain e ≠ 0}, e ∈ edges RS A := by
    intro e he
    by_contra no
    have absent : e.val ∉ full.edges := by
      intro mem
      let d := GoertzelV24RotationCycleSpace.chosenDart RS e
      have hd : RS.edgeOf d = e := GoertzelV24RotationCycleSpace.chosenDart_edgeOf RS e
      have edge : e.val = s(d.fst,d.snd) := congrArg Subtype.val hd.symm
      have old : s(d.fst,d.snd) ∈ walk.edges := by simpa [full,edge] using mem
      have adj := walk.adj_of_mem_edges old
      have same : (⟨s(d.fst,d.snd),incl adj⟩ : G.edgeSet) = e := Subtype.ext edge.symm
      exact no (same ▸ carrier adj)
    exact he (walkEdgeParity_apply_eq_zero_of_not_mem_edges full e absent)
  have subset : B ⊆ A := NestedKempeRegionExchange.face_side_subset RS A B outside
    {e | chain e ≠ 0} boundary contained base.val base.property baseOutside
  have evenB : ∀ f ∈ B, ((orbitFaceDarts RS f).card : F2) = 0 :=
    fun f hf => ZMod.natCast_eq_zero_iff_even.mpr (evenFaces f (subset hf))
  have sumZero : (∑ e : G.edgeSet, chain e) = 0 := by
    rw [← normBoundary,← indicator,sum_orbitFaceParityBoundary_eq_sum_darts]
    change (∑ dart, if dartOrbitFace RS dart ∈ B then (1 : F2) else 0) = 0
    rw [AlternatingFaceRegionParity.selected_dart_sum]
    exact Finset.sum_eq_zero evenB
  have lengthZero : (walk.length : F2) = 0 := by
    simpa only [chain,full,walk_parity_sum,Walk.length_map] using sumZero
  exact ZMod.natCast_eq_zero_iff_even.mp lengthZero

theorem colorable : H.Colorable 2 := by
  apply SimpleGraph.isBipartite_iff_forall_walk_even_length.mpr
  exact all_closed_walks_even data dual connected euler A outside evenFaces incl carrier

end
end Mettapedia.GraphTheory.FourColor.EvenFaceRegionBipartition
