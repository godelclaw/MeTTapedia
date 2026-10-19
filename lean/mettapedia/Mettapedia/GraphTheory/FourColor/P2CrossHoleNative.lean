import Mettapedia.GraphTheory.FourColor.P2CrossHoleExchange
import Mettapedia.GraphTheory.FourColor.P2DefectRelocation

/-! # Native consumer of the cross-hole exchange selector

The literal common exterior of `P2DefectRelocation` is represented by
its 46 vertices, 63 interior edges and twelve ordered contacts. Its
current colouring is the restriction after the first two actual switches.
The red/purple component from old contact one reaches new contact zero.
Thus the within-old residual is absent here and the uniform selector
supplies compatible cap colourings on the same complete final field.

This is one actual consumer. It supplies no universal occurrence or rank
comparison theorem. -/

namespace Mettapedia.GraphTheory.FourColor.P2CrossHoleNative

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24HexagonPairingTargetAwareBoundary PortTangleKempeHistory
open P2CrossHoleExchange

namespace R
export P2DefectRelocation (Edge Vertex inc commonEdges c2 c2_apply tait)
end R

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

abbrev Interior := Fin 63 × Bool
abbrev Dart := Interior ⊕ Port

def originalVertex : Fin 46 → R.Vertex := ![0,1,3,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,56,57]
def internalEdge : Fin 63 → R.Edge := ![0,1,2,3,4,5,9,10,15,16,17,18,19,20,21,22,23,24,25,26,27,28,30,31,32,33,35,36,37,38,39,40,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77]
def portEdge : Port → R.Edge := ![78,79,80,81,82,83,7,12,41,34,29,46]
def start : Fin 63 → Fin 46 := ![0,0,0,1,1,1,2,2,3,3,3,4,5,5,6,6,7,8,8,9,10,12,12,13,13,14,15,16,16,17,18,18,20,20,21,21,22,23,23,24,25,26,26,27,27,28,29,30,32,32,33,33,34,35,37,37,38,39,39,40,41,42,44]
def finish : Fin 63 → Fin 46 := ![4,35,37,2,17,22,15,24,4,11,18,5,6,10,7,45,8,9,29,10,11,13,26,14,25,15,16,17,19,20,19,36,21,36,22,34,23,24,32,25,42,27,43,28,31,29,30,31,33,41,34,38,35,36,38,45,39,40,44,41,42,43,45]
def portVertex : Port → Fin 46 := ![30,31,43,40,44,7,9,11,19,14,12,28]

def edgeOf : Dart → R.Edge
  | .inl (e,_) => internalEdge e
  | .inr p => portEdge p

def tangle : PortTangle (Fin 46) Interior Port where
  vert
    | .inl (e,b) => if b then finish e else start e
    | .inr p => portVertex p
  alpha := FullereneL0ColourContract.flip
  alpha_involutive := by rintro ⟨e,b⟩; cases b <;> rfl
  alpha_fixfree := by rintro ⟨e,b⟩; cases b <;> simp [FullereneL0ColourContract.flip]
  no_self_loops := by decide +kernel

theorem cubic : GoertzelV24PortTangleCutParity.IsCubic tangle := by
  unfold GoertzelV24PortTangleCutParity.IsCubic GoertzelV24PortTangleCutParity.dartsAt
  decide +kernel

theorem darts_read_actual_incidence : ∀ d : Dart,
    originalVertex (tangle.vert d) ∈ R.inc (edgeOf d) := by
  decide +kernel

theorem darts_read_retained_edges : ∀ d : Dart, edgeOf d ∈ R.commonEdges := by
  decide +kernel

theorem all_retained_edges_read : Finset.univ.image edgeOf = R.commonEdges := by
  decide +kernel

theorem original_vertices_exact : Function.Injective originalVertex ∧
    Finset.univ.image originalVertex = P2DefectRelocation.outsideVertices := by
  decide +kernel

theorem exact_incidence : ∀ e : R.Edge,
    (Finset.univ.filter fun d => edgeOf d = e).image
      (fun d => originalVertex (tangle.vert d)) = R.inc e := by
  decide +kernel

private theorem same_edge_vertex : ∀ d e : Dart,
    edgeOf d = edgeOf e → tangle.vert d = tangle.vert e → d = e := by
  decide +kernel

noncomputable def current : Coloring tangle where
  color d := R.tait (R.c2 (edgeOf d))
  invariant := by rintro ⟨e,b⟩; cases b <;> rfl

private theorem tait_nonzero : ∀ q : Fin 3, R.tait q ≠ 0 := by decide +kernel
private theorem tait_injective : Function.Injective R.tait := by decide +kernel

theorem current_proper : IsProper current := by
  refine ⟨fun d => tait_nonzero _,?_⟩
  intro d e same ne
  apply tait_injective.ne
  apply R.c2.valid
  refine ⟨fun h => ne (same_edge_vertex d e h same),
    darts_read_retained_edges d,darts_read_retained_edges e,?_⟩
  refine ⟨originalVertex (tangle.vert d),Finset.mem_inter.mpr ⟨darts_read_actual_incidence d,?_⟩⟩
  rw [same]
  exact darts_read_actual_incidence e

theorem current_word : word current = intermediateWord := by
  funext p
  change R.tait (R.c2 (portEdge p)) = _
  rw [R.c2_apply]
  fin_cases p <;> decide +kernel

def crossingWalk : Fin 24 → Dart := ![.inr 1,.inl (47,true),.inl (47,false),.inl (46,true),.inl (46,false),.inl (18,true),.inl (18,false),.inl (16,true),.inl (16,false),.inl (14,true),.inl (14,false),.inl (12,true),.inl (12,false),.inl (11,true),.inl (11,false),.inl (8,true),.inl (8,false),.inl (9,false),.inl (9,true),.inl (20,true),.inl (20,false),.inl (19,true),.inl (19,false),.inr 6]

theorem crossing_steps : ∀ i : Fin 23,
    KempeStep tangle current .redPurple (crossingWalk i.castSucc) (crossingWalk i.succ) := by
  unfold KempeStep pairActiveDart pairActiveColor Color.twoColor
  change ∀ i : Fin 23,
    (R.tait (R.c2 _) = red ∨ R.tait (R.c2 _) = purple) ∧
    (R.tait (R.c2 _) = red ∨ R.tait (R.c2 _) = purple) ∧ _
  simp only [R.c2_apply]
  decide +kernel

theorem actual_crossing : KempeConnected tangle current .redPurple (.inr 1) (.inr 6) := by
  have connected (i : Fin 24) : KempeConnected tangle current .redPurple
      (crossingWalk 0) (crossingWalk i) := by
    induction i using Fin.induction with
    | zero => exact Relation.EqvGen.refl _
    | succ i ih => exact Relation.EqvGen.trans _ _ _ ih (.rel _ _ (crossing_steps i))
  exact connected 23

theorem actual_mate : physicalMate tangle cubic current current_proper .redPurple 1 = 6 := by
  have root_active : pairActiveDart current .redPurple (.inr 1) := by
    change pairActiveColor .redPurple (word current 1)
    rw [current_word]
    exact (active_iff 1).mpr (Or.inl rfl)
  apply (physicalMate_eq_iff_of_active tangle cubic current current_proper .redPurple 1 6
    root_active).mpr
  refine ⟨by decide,?_,actual_crossing⟩
  change pairActiveColor .redPurple (word current 6)
  rw [current_word]
  exact (active_iff 6).mpr (by simp [active])

/-- A closed native application of the arbitrary-exterior selector. -/
theorem selected_actual_relocation :
    ∃ d : Coloring tangle, History tangle current d ∧ IsProper d ∧ Prepared (word d) := by
  rcases actual_exchange tangle cubic current current_proper current_word with residual | result
  · rw [actual_mate] at residual
    exact (by decide : (6 : Port) ≠ 4) residual |>.elim
  · exact result

end Mettapedia.GraphTheory.FourColor.P2CrossHoleNative
