import Mettapedia.GraphTheory.FourColor.FacialMatchingPreparation
import Mettapedia.GraphTheory.FourColor.JointMatchingPhase

/-! # Lifting a valid facial hexagon matching flip

Two proper fields retain the same passive matching away from a facial
hexagon and exchange its alternating halves. The same outside paths carry
the relative phase of both fields. Their noncrossing six-port matching
forces compatible preparation choices on each whole original component.

The resulting history reaches the supplied complete second field. This is
a transport law for valid matching flips, not a supply theorem for a
matching with a colourable complement or for successful L0 selection.
-/

open _root_.SimpleGraph
namespace Mettapedia.GraphTheory.FourColor.FacialMatchingFlipLift

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

def phase {α : Type*} [DecidableEq α] (r a b : α) : Bool :=
  Bool.xor (decide (a = r)) (decide (b = r))

private theorem phase_opposite {α : Type*} [DecidableEq α]
    (r p a a' b b' : α) (aa : a = r ∨ a = p) (aa' : a' = r ∨ a' = p)
    (bb : b = r ∨ b = p) (bb' : b' = r ∨ b' = p)
    (different : a ≠ a') (different' : b ≠ b') :
    phase r a b = phase r a' b' := by
  rcases aa with rfl | rfl <;> rcases aa' with rfl | rfl <;>
    rcases bb with rfl | rfl <;> rcases bb' with rfl | rfl <;>
    simp_all [phase, ne_comm]

section Paths
variable {V α : Type*} [DecidableEq α] {G H : SimpleGraph V}
    (C D : G.EdgeColoring α) (r p : α) (incl : H ≤ G)
    (activeC : ∀ {x y} (h : H.Adj x y), C ⟨s(x,y),incl h⟩ = r ∨ C ⟨s(x,y),incl h⟩ = p)
    (activeD : ∀ {x y} (h : H.Adj x y), D ⟨s(x,y),incl h⟩ = r ∨ D ⟨s(x,y),incl h⟩ = p)

include incl activeC activeD

/-- The relative phase of two proper two-colour readings is transported
along the same actual outside path. No parity of the path is assumed. -/
theorem endpoint_phase {u v : V} (walk : H.Walk u v) (trail : walk.IsTrail)
    (e f e' f' : G.edgeSet) (eu : u ∈ e.val) (fu : u ∈ f.val)
    (ev : v ∈ e'.val) (fv : v ∈ f'.val)
    (ea : C e = r ∨ C e = p) (fa : D f = r ∨ D f = p)
    (ea' : C e' = r ∨ C e' = p) (fa' : D f' = r ∨ D f' = p)
    (enot : e.val ∉ walk.edges) (fnot : f.val ∉ walk.edges)
    (enot' : e'.val ∉ walk.edges) (fnot' : f'.val ∉ walk.edges)
    (empty : walk.Nil → e ≠ e' ∧ f ≠ f') :
    phase r (C e) (D f) = phase r (C e') (D f') := by
  induction walk generalizing e f with
  | nil =>
      exact phase_opposite r p _ _ _ _ ea ea' fa fa'
        (C.valid (lineGraph_adj_iff_exists.mpr ⟨(empty (by simp)).1,_,eu,ev⟩))
        (D.valid (lineGraph_adj_iff_exists.mpr ⟨(empty (by simp)).2,_,fu,fv⟩))
  | @cons u w v h tail ih =>
      let first : G.edgeSet := ⟨s(u,w),incl h⟩
      have neC : e ≠ first := fun same => enot (by simp [same,first])
      have neD : f ≠ first := fun same => fnot (by simp [same,first])
      have begin := phase_opposite r p _ _ _ _ ea (activeC h) fa (activeD h)
        (C.valid (lineGraph_adj_iff_exists.mpr ⟨neC,u,eu,Sym2.mem_mk_left _ _⟩))
        (D.valid (lineGraph_adj_iff_exists.mpr ⟨neD,u,fu,Sym2.mem_mk_left _ _⟩))
      rw [begin]
      apply ih trail.of_cons first first (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
        ev fv (activeC h) (activeD h)
        ((Walk.isTrail_cons h tail).mp trail).2
        ((Walk.isTrail_cons h tail).mp trail).2
        (fun mem => enot' (by simp [mem])) (fun mem => fnot' (by simp [mem]))
      intro _
      exact ⟨fun same => enot' (by simp [← same,first]),
        fun same => fnot' (by simp [← same,first])⟩

end Paths

open L0RimCoclosure HexagonExcursionExchange

private def interval (k : Fin 5) (i : Fin 6) : Finset (Fin 6) :=
  Finset.univ.filter fun j => min i.val (fullMate k i).val ≤ j.val ∧
    j.val ≤ max i.val (fullMate k i).val

private theorem interval_geometry : ∀ (k : Fin 5) (i : Fin 6),
    i ∈ interval k i ∧ fullMate k i ∈ interval k i ∧
    (∀ j ∈ interval k i, fullMate k j ∈ interval k i) ∧
    (((∀ j ∈ interval k i, before j ∈ interval k i) ∧
       (∀ j ∈ interval k i \ {i,fullMate k i}, after j ∈ interval k i \ {i,fullMate k i})) ∨
     ((∀ j ∈ interval k i, after j ∈ interval k i) ∧
       (∀ j ∈ interval k i \ {i,fullMate k i}, before j ∈ interval k i \ {i,fullMate k i}))) := by
  decide +kernel

private def bit (x : Bool) : F2 := if x then 1 else 0
private theorem bit_injective : Function.Injective bit := by decide +kernel
private theorem bit_xor : ∀ a b, bit (Bool.xor a b) = bit a + bit b := by decide +kernel

/-- The two complete endpoint readings share the same outside excursions.
Noncrossing makes their local phase choices compatible in the old field. -/
theorem terminal_phase_law (mate : Fin 6 → Fin 6) (full : FullMatching mate)
    (u v : Fin 6 → Bool) (old : ∀ i, u (before i) = u i)
    (new : ∀ i, v (after i) = v i)
    (transport : ∀ i, Bool.xor (u i) (v i) = Bool.xor (u (mate i)) (v (mate i))) :
    ∀ i, u i = u (mate i) := by
  obtain ⟨k,mateEq⟩ := full_matching_exhaustive mate full
  subst mate
  intro i
  obtain ⟨left,right,closed,sides⟩ := interval_geometry k i
  have invB : Function.Involutive before := by unfold Function.Involutive; decide +kernel
  have invA : Function.Involutive after := by unfold Function.Involutive; decide +kernel
  have movedB : ∀ j, before j ≠ j := by decide +kernel
  have movedA : ∀ j, after j ≠ j := by decide +kernel
  let U : Fin 6 → F2 := fun j => bit (u j)
  let W : Fin 6 → F2 := fun j => bit (v j)
  have phaseEq (j : Fin 6) : U (fullMate k j) + W (fullMate k j) = U j + W j := by
    simpa only [U,W,bit_xor] using (congrArg bit (transport j)).symm
  apply bit_injective
  rcases sides with ⟨oldClosed,newClosed⟩ | ⟨newClosed,oldClosed⟩
  · exact (JointMatchingPhase.two_boundary_transport (interval k i) before after (fullMate k)
      invB invA full.1 movedB movedA full.2.1 i (fullMate k i) (full.2.1 i).symm left right rfl
      oldClosed newClosed closed U W (fun j => congrArg bit (old j))
      (fun j => congrArg bit (new j)) phaseEq).1
  · exact (JointMatchingPhase.two_boundary_transport (interval k i) after before (fullMate k)
      invA invB full.1 movedA movedB full.2.1 i (fullMate k i) (full.2.1 i).symm left right rfl
      newClosed oldClosed closed W U (fun j => congrArg bit (new j))
      (fun j => congrArg bit (old j)) (fun j => by simpa only [add_comm] using phaseEq j)).2

section Face
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24OrbitFaceTwoSided GoertzelV24OrbitFaceCurvatureBulk SimpleGraphDartRotation
open FacialHexagonColourExchange FacialMatchingPreparation

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (data : Data G) (center : Fin 6 → data.toRotationSystem.D)
    (step : ∀ i, data.toRotationSystem.phi (center i) = center (i+1))
    (C D : G.EdgeColoring (Fin 3)) (r b p : Fin 3)
    (pattern : ∀ i, if i.val % 2 = 0 then
      C (hexEdge data center i) = r ∨ C (hexEdge data center i) = p
      else C (hexEdge data center i) = b)
    (newPattern : ∀ i, if i.val % 2 = 0 then D (hexEdge data center i) = b
      else D (hexEdge data center i) = r ∨ D (hexEdge data center i) = p)
    (off : ∀ e, e ∉ hexChain data center → (D e = b ↔ C e = b))
    (rb : r ≠ b) (pb : p ≠ b) (rp : r ≠ p)

local instance canonicalNeighbors (J : SimpleGraph V) [DecidableRel J.Adj] (v : V) :
    Fintype (J.neighborSet v) := Subtype.fintype _

def newIndex : Fin 6 → Fin 6 := ![5,1,1,3,3,5]
def newFaceEdge (i : Fin 6) : G.edgeSet := hexEdge data center (newIndex i)

include step in
theorem new_incident (i : Fin 6) : port data center i ∈ (newFaceEdge data center i).val := by
  change port data center i ∈ (center (newIndex i)).edge
  rw [FacialSixPortPlanarity.center_edge data center step]
  fin_cases i <;> simp [newIndex]

include newPattern in
theorem new_active (i : Fin 6) : D (newFaceEdge data center i) = r ∨
    D (newFaceEdge data center i) = p := by
  have odd : ∀ i : Fin 6, (newIndex i).val % 2 ≠ 0 := by decide +kernel
  simpa only [newFaceEdge,odd i,ite_false] using newPattern (newIndex i)

private theorem active_of_ne_passive : ∀ r b p x : Fin 3,
    r ≠ b → p ≠ b → r ≠ p → x ≠ b → x = r ∨ x = p := by decide +kernel

include step pattern rb pb in
theorem cut_edge_not_hex {x y : V} (h : (cut data center C r p).Adj x y)
    (i : Fin 6) : s(x,y) ≠ (center i).edge := by
  intro same
  rw [FacialSixPortPlanarity.center_edge data center step] at same
  rcases Sym2.eq_iff.mp same with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact cut_avoids data center step C r b p pattern rb pb i h
  · exact cut_avoids data center step C r b p pattern rb pb i h.symm

include step pattern off rb pb rp in
theorem cut_active_second {x y : V} (h : (cut data center C r p).Adj x y) :
    D ⟨s(x,y),cut_le data center C r p h⟩ = r ∨
      D ⟨s(x,y),cut_le data center C r p h⟩ = p := by
  let e : G.edgeSet := ⟨s(x,y),cut_le data center C r p h⟩
  have noHex : e ∉ hexChain data center := by
    intro mem
    obtain ⟨i,same⟩ := (mem_hexChain data center e).mp mem
    exact cut_edge_not_hex data center step C r b p pattern rb pb h i
      (congrArg Subtype.val same).symm
  have oldNot : C e ≠ b := by
    rcases h.1.choose_spec with red | purple
    · exact fun same => rb (red.symm.trans same)
    · exact fun same => pb (purple.symm.trans same)
  exact active_of_ne_passive r b p (D e) rb pb rp (fun same => oldNot ((off e noHex).mp same))

include step pattern rb pb in
theorem hex_not_on_cut_walk {x y : V} (walk : (cut data center C r p).Walk x y) (i : Fin 6) :
    (hexEdge data center i).val ∉ walk.edges := by
  intro mem
  have present : (center i).edge ∈ (walk.mapLe (cut_le data center C r p)).edges := by
    simpa only [Walk.edges_mapLe_eq_edges,hexEdge] using mem
  exact FacialSixPortPlanarity.mapped_walk_avoids data center step
    (cut data center C r p) (cut_le data center C r p)
    (cut_avoids data center step C r b p pattern rb pb) walk present i rfl

include step pattern newPattern off rb pb rp in
theorem outside_phase (injective : Function.Injective (port data center))
    (mate : Fin 6 → Fin 6) (full : FullMatching mate)
    (links : SixPortComponentExchange.OutsideMatching (cut data center C r p) (port data center) mate)
    (i : Fin 6) :
    phase r (C (pairedFaceEdge data center i)) (D (newFaceEdge data center i)) =
      phase r (C (pairedFaceEdge data center (mate i))) (D (newFaceEdge data center (mate i))) := by
  obtain ⟨walk,path⟩ := ((links i (mate i)).mpr (Or.inr rfl)).exists_isPath
  apply endpoint_phase C D r p (cut_le data center C r p)
    (fun h => h.1.choose_spec)
    (fun h => cut_active_second data center step C D r b p pattern off rb pb rp h)
    walk path.isTrail
    (pairedFaceEdge data center i) (newFaceEdge data center i)
    (pairedFaceEdge data center (mate i)) (newFaceEdge data center (mate i))
    (missing_incident data center step i) (new_incident data center step i)
    (missing_incident data center step (mate i)) (new_incident data center step (mate i))
    (missing_active data center C r b p pattern i) (new_active data center D r b p newPattern i)
    (missing_active data center C r b p pattern (mate i)) (new_active data center D r b p newPattern (mate i))
    (hex_not_on_cut_walk data center step C r b p pattern rb pb walk (pairingIndex i))
    (hex_not_on_cut_walk data center step C r b p pattern rb pb walk (newIndex i))
    (hex_not_on_cut_walk data center step C r b p pattern rb pb walk (pairingIndex (mate i)))
    (hex_not_on_cut_walk data center step C r b p pattern rb pb walk (newIndex (mate i)))
  intro empty
  exact False.elim ((full.2.1 i) (injective empty.eq).symm)

include step pattern newPattern off rb pb rp in
theorem outside_colours_second (injective : Function.Injective (port data center))
    (mate : Fin 6 → Fin 6) (full : FullMatching mate)
    (links : SixPortComponentExchange.OutsideMatching (cut data center C r p) (port data center) mate)
    (i : Fin 6) : C (pairedFaceEdge data center i) = C (pairedFaceEdge data center (mate i)) := by
  let u : Fin 6 → Bool := fun j => decide (C (pairedFaceEdge data center j) = r)
  let v : Fin 6 → Bool := fun j => decide (D (newFaceEdge data center j) = r)
  have oldIndex : ∀ j : Fin 6, pairingIndex (before j) = pairingIndex j := by decide +kernel
  have nextIndex : ∀ j : Fin 6, newIndex (after j) = newIndex j := by decide +kernel
  have same := terminal_phase_law mate full u v
    (fun j => by simp only [u,pairedFaceEdge,oldIndex])
    (fun j => by simp only [v,newFaceEdge,nextIndex])
    (fun j => outside_phase data center step C D r b p pattern newPattern off rb pb rp injective mate full links j) i
  change decide (C (pairedFaceEdge data center i) = r) =
    decide (C (pairedFaceEdge data center (mate i)) = r) at same
  rcases missing_active data center C r b p pattern i with h | h <;>
    rcases missing_active data center C r b p pattern (mate i) with k | k <;>
    simp_all

variable
    (twoSided : OrbitFacesTwoSided data.toRotationSystem)
    (dual : (interiorDualGraph (orbitFaceBoundary data.toRotationSystem)
      (Finset.univ : Finset (OrbitFace data.toRotationSystem))).Connected)
    (connected : G.Connected) (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (cubic : data.toRotationSystem.IsCubic) (rotation : VertexRotationCyclic data.toRotationSystem)
    (injective : Function.Injective (port data center))

include step pattern newPattern off rb pb rp twoSided dual connected sphere cubic rotation injective

/-- An actual valid second matching rules out contradictory preparation
requests on one original whole component. -/
theorem component_colours (K : (C.bicoloredSubgraph r p).ConnectedComponent) (i j : Fin 6)
    (hi : pairedFaceEdge data center i ∈ C.kempeComponentSet r p K)
    (hj : pairedFaceEdge data center j ∈ C.kempeComponentSet r p K) :
    C (pairedFaceEdge data center i) = C (pairedFaceEdge data center j) := by
  have regular := CubicTwoColourGraph.degree_two C (cubic_degrees data cubic) r p rp
  obtain ⟨mate,inv,moved,links⟩ := matching_exists data center step C r b p pattern regular injective
  have planar := FacialSixPortPlanarity.outside_matching_noncrossing data center step
    (cut data center C r p) (cut_le data center C r p) (cut_avoids data center step C r b p pattern rb pb)
    twoSided dual connected sphere cubic rotation injective mate inv links
  have reach := component_vertices_reachable C r p K _ _ hi hj
    (missing_incident data center step i) (missing_incident data center step j)
  have h := (SixPortComponentExchange.terminal_reachable_iff (cut data center C r p)
    (port data center) mate links i j).mp
    (by rwa [restore data center step C r b p pattern])
  have localSame (k : Fin 6) : pairedFaceEdge data center (before k) = pairedFaceEdge data center k := by
    have indexSame : pairingIndex (before k) = pairingIndex k := by fin_cases k <;> decide +kernel
    simp only [pairedFaceEdge,indexSame]
  have along (k l : Fin 6) (edge : (joined mate).Adj k l) :
      C (pairedFaceEdge data center k) = C (pairedFaceEdge data center l) := by
    rcases edge.2 with eq | eq | eq | eq
    · rw [← eq,localSame]
    · rw [← eq,localSame]
    · rw [← eq]
      exact outside_colours_second data center step C D r b p pattern newPattern off rb pb rp
        injective mate ⟨inv,moved,planar⟩ links k
    · rw [← eq]
      exact (outside_colours_second data center step C D r b p pattern newPattern off rb pb rp
        injective mate ⟨inv,moved,planar⟩ links l).symm
  obtain ⟨walk⟩ := h
  clear hi hj reach
  induction walk with
  | nil => rfl
  | cons adj tail ih => exact (along _ _ adj).trans ih

theorem prepared_missing_second (i : Fin 6) :
    prepare data center C r p (pairedFaceEdge data center i) = r := by
  classical
  let e := pairedFaceEdge data center i
  have active := missing_active data center C r b p pattern i
  let K := (C.bicoloredSubgraph r p).connectedComponentMk ⟨e,active⟩
  have mem : e ∈ C.kempeComponentSet r p K := C.mem_kempeComponentSet_self active
  rw [prepare,_root_.SimpleGraph.KempeComponentChoices.component_readback _ _ _ _ K mem]
  by_cases purple : C e = p
  · have chosen : (decide (∃ j : Fin 6, C (pairedFaceEdge data center j) = p ∧
        pairedFaceEdge data center j ∈ C.kempeComponentSet r p K)) = true :=
      decide_eq_true ⟨i,purple,mem⟩
    simp only [chosen,ite_true,purple,Equiv.swap_apply_right]
  · have red : C e = r := active.resolve_right purple
    have notChosen : (decide (∃ j : Fin 6, C (pairedFaceEdge data center j) = p ∧
        pairedFaceEdge data center j ∈ C.kempeComponentSet r p K)) = false := by
      apply decide_eq_false
      rintro ⟨j,colour,member⟩
      have coherent := component_colours data center step C D r b p pattern newPattern off rb pb rp
        twoSided dual connected sphere cubic rotation injective K i j mem member
      exact rp (red.symm.trans (coherent.trans colour))
    simp only [notChosen,Bool.false_eq_true,ite_false]
    exact red

theorem prepared_pattern_second (i : Fin 6) :
    prepare data center C r p (hexEdge data center i) = if i.val % 2 = 0 then r else b := by
  by_cases even : i.val % 2 = 0
  · have same : pairingIndex i = i := by fin_cases i <;> simp_all [pairingIndex]
    rw [ite_eq_left even]
    simpa only [pairedFaceEdge,same] using prepared_missing_second data center step C D r b p pattern
      newPattern off rb pb rp twoSided dual connected sphere cubic rotation injective i
  · have blue : C (hexEdge data center i) = b := by simpa only [even,ite_false] using pattern i
    rw [ite_eq_right even,prepared_passive data center C r b p rb pb _ blue,blue]

/-- Every valid facial matching flip has a physical Kempe-history lift to
the complete supplied endpoint. The remaining two colours may change
along arbitrarily long excursions; no independent marginal choice is used. -/
theorem matching_flip_reachable : D ∈ G.EdgeKempeClosure C := by
  classical
  let prepared := prepare data center C r p
  have shape := prepared_pattern_second data center step C D r b p pattern newPattern off rb pb rp
    twoSided dual connected sphere cubic rotation injective
  obtain ⟨next,move,formula⟩ := exists_actual_hex_flip data center step prepared r b shape injective
  have preparation : prepared ∈ G.EdgeKempeClosure C :=
    C.mem_kempeClosure_of_pointwise_swap prepared r p (prepared_pointwise data center C r p)
  have middle : next ∈ G.EdgeKempeClosure C := G.mem_edgeKempeClosure_of_step preparation move
  have samePassive (e : G.edgeSet) : next e = b ↔ D e = b := by
    by_cases face : e ∈ hexChain data center
    · obtain ⟨i,rfl⟩ := (mem_hexChain data center e).mp face
      rw [formula,ite_eq_left ((mem_hexChain data center _).mpr ⟨i,rfl⟩),shape i]
      by_cases even : i.val % 2 = 0
      · have blue : D (hexEdge data center i) = b := by simpa only [even,ite_true] using newPattern i
        simp [even,blue]
      · have active : D (hexEdge data center i) = r ∨ D (hexEdge data center i) = p := by
          simpa only [even,ite_false] using newPattern i
        simp only [even,ite_false,Equiv.swap_apply_right]
        exact ⟨fun bad => (rb bad).elim,fun blue => (active.elim
          (fun red => rb (red.symm.trans blue)) (fun purple => pb (purple.symm.trans blue))).elim⟩
    · rw [formula,ite_eq_right face]
      exact (prepared_passive_iff data center C r b p rb pb e).trans (off e face).symm
  have final : D ∈ G.EdgeKempeClosure next := by
    apply next.mem_kempeClosure_of_pointwise_swap D r p
    intro e
    by_cases blue : D e = b
    · exact Or.inl (blue.trans ((samePassive e).mpr blue).symm)
    · have first := active_of_ne_passive r b p (next e) rb pb rp
        (fun h => blue ((samePassive e).mp h))
      have second := active_of_ne_passive r b p (D e) rb pb rp blue
      rcases first with h | h <;> rcases second with k | k <;> simp [h,k]
  exact G.edgeKempeClosure_subset_of_mem middle final

/-- Restriction keeps the same complete endpoint and supplies genuine
component histories even when a source component splits at the removed piece. -/
theorem exterior_matching_flip_reachable (retained : Set V) :
    Relation.ReflTransGen
      ((FacialHexagonExteriorExchange.exteriorLineGraph G retained).KempeStep)
      (FacialHexagonExteriorExchange.restrict C retained)
      (FacialHexagonExteriorExchange.restrict D retained) := by
  have history : Relation.ReflTransGen (G.lineGraph.KempeStepAvoiding (∅ : Set G.edgeSet)) C D := by
    rw [_root_.SimpleGraph.kempeStepAvoiding_empty]
    exact matching_flip_reachable data center step C D r b p pattern newPattern off rb pb rp
      twoSided dual connected sphere cubic rotation injective
  exact Relation.ReflTransGen.mono (fun _ _ h => h.kempeStep) _ _
    (_root_.SimpleGraph.kempe_path_comp
      (.ofLE (FacialHexagonExteriorExchange.exterior_le retained)) history)

end Face

end Mettapedia.GraphTheory.FourColor.FacialMatchingFlipLift
