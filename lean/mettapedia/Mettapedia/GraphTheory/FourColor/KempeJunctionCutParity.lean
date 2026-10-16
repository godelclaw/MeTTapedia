import Mettapedia.GraphTheory.FourColor.GoertzelV24TwoEdgeCut
import Mettapedia.GraphTheory.FourColor.GoertzelV24RotationVertexCutProfile

/-! # Cut parity at the common support of two Kempe components

The common vertex support of two components sharing a colour is closed
under the matching of that colour. Its actual primal edge boundary omits
that colour and has even size. If both shores contain cycles, cyclic
five-edge-connectivity therefore gives a lower bound of six, not five.
-/

namespace Mettapedia.GraphTheory.FourColor.KempeJunctionCutParity

open scoped BigOperators

noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (RS : RotationSystem V E)

/-- The original vertices incident to the whole actual component. -/
def vertices (C : RS.EdgeColoring Color) (a b : Color)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent) : Finset V :=
  Finset.univ.filter fun v =>
    ∃ e, e ∈ C.kempeComponentSet a b K ∧ v ∈ RS.endpoints e

theorem mem_vertices (C : RS.EdgeColoring Color) (a b : Color)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent) (v : V) :
    v ∈ vertices RS C a b K ↔
      ∃ e, e ∈ C.kempeComponentSet a b K ∧ v ∈ RS.endpoints e := by
  simp [vertices]

/-- Every active edge at a vertex of a whole component belongs to it. -/
theorem incident_active_mem (C : RS.EdgeColoring Color) (a b : Color)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent)
    {v : V} (hv : v ∈ vertices RS C a b K) {e : E}
    (incident : v ∈ RS.endpoints e) (active : C e = a ∨ C e = b) :
    e ∈ C.kempeComponentSet a b K := by
  obtain ⟨f,hf,vf⟩ := (mem_vertices RS C a b K v).mp hv
  by_cases eq : f = e
  · exact eq ▸ hf
  · exact C.mem_kempeComponentSet_of_adj hf ⟨eq,v,vf,incident⟩ active

/-- The common-colour matching cannot leave the common vertex support. -/
theorem common_colour_closed (C : RS.EdgeColoring Color) (a b c d shared : Color)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent)
    (L : (C.bicoloredSubgraph c d).ConnectedComponent)
    (left : shared = a ∨ shared = b) (right : shared = c ∨ shared = d)
    {v : V} (hv : v ∈ vertices RS C a b K ∩ vertices RS C c d L)
    {e : E} (incident : v ∈ RS.endpoints e) (colour : C e = shared) :
    RS.endpoints e ⊆ vertices RS C a b K ∩ vertices RS C c d L := by
  have inK := incident_active_mem RS C a b K (Finset.mem_inter.mp hv).1
    incident (by rwa [colour])
  have inL := incident_active_mem RS C c d L (Finset.mem_inter.mp hv).2
    incident (by rwa [colour])
  intro w hw
  exact Finset.mem_inter.mpr
    ⟨(mem_vertices RS C a b K w).mpr ⟨e,inK,hw⟩,
     (mem_vertices RS C c d L w).mpr ⟨e,inL,hw⟩⟩

/-- No common-colour edge crosses this literal vertex shore. -/
theorem boundary_omits_common_colour (C : RS.EdgeColoring Color) (a b c d shared : Color)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent)
    (L : (C.bicoloredSubgraph c d).ConnectedComponent)
    (left : shared = a ∨ shared = b) (right : shared = c ∨ shared = d)
    {e : E} (cut : e ∈ RS.vertexSideEdgeBoundary
      (vertices RS C a b K ∩ vertices RS C c d L)) : C e ≠ shared := by
  intro colour
  let I := vertices RS C a b K ∩ vertices RS C c d L
  have cardOne : (RS.endpoints e ∩ I).card = 1 :=
    (RS.mem_vertexSideEdgeBoundary_iff).mp cut
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < (RS.endpoints e ∩ I).card)
  have allInside := common_colour_closed RS C a b c d shared K L left right
    (Finset.mem_inter.mp hv).2 (Finset.mem_inter.mp hv).1 colour
  have equal : RS.endpoints e ∩ I = RS.endpoints e := Finset.inter_eq_left.mpr allInside
  rw [equal,RS.endpoints_card_two] at cardOne
  omega

/-- The standard Tait cut equation forces an even cut if one nonzero
colour is absent. This does not require planarity or simple edges. -/
theorem even_boundary_of_missing_colour (cubic : RS.IsCubic)
    (C : RS.EdgeColoring Color) (tait : RS.IsTaitEdgeColoring C)
    (I : Finset V) (a : Color) (nonzero : a ≠ 0)
    (missing : ∀ e ∈ RS.vertexSideEdgeBoundary I, C e ≠ a) :
    Even (RS.vertexSideEdgeBoundary I).card := by
  have cutSum := RS.vertexSideEdgeBoundary_colorSum_eq_zero_of_isTaitEdgeColoring
    cubic C tait I
  let q : Color →+ F2 :=
    { toFun := fun x => a.2 * x.1 + a.1 * x.2
      map_zero' := by simp
      map_add' := by intro x y; simp [mul_add]; ring }
  have one : ∀ e ∈ RS.vertexSideEdgeBoundary I, q (C e) = 1 := by
    intro e he
    rcases eq_red_or_eq_blue_or_eq_purple_of_ne_zero a nonzero with rfl | rfl | rfl <;>
      rcases eq_red_or_eq_blue_or_eq_purple_of_ne_zero (C e) (tait e) with h | h | h <;>
      simp_all [q,red,blue,purple]
  apply ZMod.natCast_eq_zero_iff_even.mp
  calc
    ((RS.vertexSideEdgeBoundary I).card : F2) =
        ∑ e ∈ RS.vertexSideEdgeBoundary I, q (C e) := by
      calc
        _ = ∑ _e ∈ RS.vertexSideEdgeBoundary I, (1 : F2) := by simp
        _ = _ := Finset.sum_congr rfl fun e he => (one e he).symm
    _ = q (∑ e ∈ RS.vertexSideEdgeBoundary I, C e) := (map_sum q _ _).symm
    _ = 0 := by rw [cutSum,q.map_zero]

/-- The actual junction cut has even size, independently of its facial
description or whether either shore contains a cycle. -/
theorem even_common_boundary (cubic : RS.IsCubic)
    (C : RS.EdgeColoring Color) (tait : RS.IsTaitEdgeColoring C)
    (a b c d shared : Color) (nonzero : shared ≠ 0)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent)
    (L : (C.bicoloredSubgraph c d).ConnectedComponent)
    (left : shared = a ∨ shared = b) (right : shared = c ∨ shared = d) :
    Even (RS.vertexSideEdgeBoundary
      (vertices RS C a b K ∩ vertices RS C c d L)).card :=
  even_boundary_of_missing_colour RS cubic C tait _ shared nonzero
    (fun _ h => boundary_omits_common_colour RS C a b c d shared K L left right h)

/-- A junction cut can never have the odd size required by a cyclic
five-cut classification theorem. -/
theorem common_boundary_ne_five (cubic : RS.IsCubic)
    (C : RS.EdgeColoring Color) (tait : RS.IsTaitEdgeColoring C)
    (a b c d shared : Color) (nonzero : shared ≠ 0)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent)
    (L : (C.bicoloredSubgraph c d).ConnectedComponent)
    (left : shared = a ∨ shared = b) (right : shared = c ∨ shared = d) :
    (RS.vertexSideEdgeBoundary
      (vertices RS C a b K ∩ vertices RS C c d L)).card ≠ 5 := by
  obtain ⟨n,size⟩ := even_common_boundary RS cubic C tait a b c d shared nonzero K L left right
  omega

/-- For graph-backed data this is the very same primal cut used by the
cyclic edge-connectivity interface. -/
theorem vertexSetCrossingEdges_eq_boundary (I : Finset V) :
    GoertzelV24RotationVertexCutProfile.vertexSetCrossingEdges RS I =
      RS.vertexSideEdgeBoundary I := by
  ext e
  rw [GoertzelV24RotationVertexCutProfile.mem_vertexSetCrossingEdges_iff,
    RS.mem_vertexSideEdgeBoundary_iff]
  exact GoertzelV24RotationVertexCutProfile.edgeCrossesVertexSet_iff_card_inter_eq_one RS I e

/-- When both shores really contain cycles, cyclic five-edge-connectivity
and the missing-colour parity bound the actual junction cut below by six. -/
theorem six_le_common_boundary
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (data : SimpleGraphDartRotation.Data G)
    (cubic : data.toRotationSystem.IsCubic)
    (C : data.toRotationSystem.EdgeColoring Color)
    (tait : data.toRotationSystem.IsTaitEdgeColoring C)
    (a b c d shared : Color) (nonzero : shared ≠ 0)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent)
    (L : (C.bicoloredSubgraph c d).ConnectedComponent)
    (left : shared = a ∨ shared = b) (right : shared = c ∨ shared = d)
    (cyclic : CyclicallyFiveEdgeConnected G)
    (inside : HasCycleOnSide G (fun v =>
      v ∈ vertices data.toRotationSystem C a b K ∩ vertices data.toRotationSystem C c d L))
    (outside : HasCycleOnSide G (fun v =>
      v ∉ vertices data.toRotationSystem C a b K ∩ vertices data.toRotationSystem C c d L)) :
    6 ≤ (data.toRotationSystem.vertexSideEdgeBoundary
      (vertices data.toRotationSystem C a b K ∩ vertices data.toRotationSystem C c d L)).card := by
  have lower := GoertzelV24RotationVertexCutProfile.five_le_card_vertexSetCrossingEdges_of_cycles
    data _ cyclic inside outside
  rw [vertexSetCrossingEdges_eq_boundary] at lower
  have ne := common_boundary_ne_five data.toRotationSystem cubic C tait a b c d shared nonzero
    K L left right
  omega

end
end Mettapedia.GraphTheory.FourColor.KempeJunctionCutParity
