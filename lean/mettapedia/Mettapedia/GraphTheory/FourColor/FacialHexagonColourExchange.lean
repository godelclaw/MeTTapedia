import Mettapedia.GraphTheory.FourColor.CubicTwoColourGraph
import Mettapedia.GraphTheory.FourColor.TwoRegularMatchingCut
import Mettapedia.GraphTheory.FourColor.FacialSixPortPlanarity
import Mettapedia.GraphTheory.Kempe.Chain

/-! # Joint connections extracted from an actual coloured facial hexagon

Cut the three common-colour edges of an alternating facial hexagon out of
the current two-colour graph. Proper cubic colouring supplies degrees two;
the actual cut supplies degrees one at the six hexagon vertices. Endpoint
counting derives the matching, and spherical facial geometry derives its
noncrossing property. The outside relation is not supplied as a choice.
The resulting exchange is an actual maximal Kempe-component switch, and
the proof identifies its complete new two-colour graph. A shared old
component strictly shrinks. The source is a proper colouring of the full
simple cubic map; occurrence supply and arbitrary open-exterior repair are
not asserted here.
-/

namespace Mettapedia.GraphTheory.FourColor.FacialHexagonColourExchange

open SimpleGraph
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24OrbitFaceTwoSided GoertzelV24OrbitFaceCurvatureBulk
open SimpleGraphDartRotation

set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (center : Fin 6 → data.toRotationSystem.D)
  (step : ∀ i, data.toRotationSystem.phi (center i) = center (i+1))

local instance canonicalNeighbors (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    Fintype (H.neighborSet v) := Subtype.fintype _

abbrev port := FacialSixPortPlanarity.port data center

def hexEdge (i : Fin 6) : G.edgeSet := ⟨(center i).edge,(center i).edge_mem⟩

include step

theorem face_adj (i : Fin 6) : G.Adj (port data center i) (port data center (i+1)) := by
  change G.Adj (center i).fst (FacialSixPortPlanarity.port data center (i+1))
  rw [← FacialSixPortPlanarity.center_snd data center step i]
  exact (center i).adj

theorem face_edge (i : Fin 6) :
    (⟨s(port data center i,port data center (i+1)),face_adj data center step i⟩ : G.edgeSet) =
      hexEdge data center i :=
  Subtype.ext (FacialSixPortPlanarity.center_edge data center step i).symm

theorem hexEdge_injective (injective : Function.Injective (port data center)) :
    Function.Injective (hexEdge data center) := by
  have ringInjective : Function.Injective (fun i : Fin 6 => s(i,i+1)) := by
    unfold Function.Injective
    decide +kernel
  intro i j same
  apply ringInjective
  apply Sym2.map.injective injective
  change s(port data center i,port data center (i+1)) =
    s(port data center j,port data center (j+1))
  rw [← FacialSixPortPlanarity.center_edge data center step i,
    ← FacialSixPortPlanarity.center_edge data center step j]
  exact congrArg Subtype.val same

theorem hex_adjacent (injective : Function.Injective (port data center)) (i : Fin 6) :
    G.lineGraph.Adj (hexEdge data center i) (hexEdge data center (i+1)) := by
  have next_ne : ∀ i : Fin 6, i ≠ i+1 := by decide +kernel
  apply lineGraph_adj_iff_exists.mpr
  refine ⟨(hexEdge_injective data center step injective).ne (next_ne i),
    port data center (i+1),?_,?_⟩
  · change port data center (i+1) ∈ (center i).edge
    rw [FacialSixPortPlanarity.center_edge data center step i]
    exact Sym2.mem_mk_right _ _
  · change port data center (i+1) ∈ (center (i+1)).edge
    rw [FacialSixPortPlanarity.center_edge data center step (i+1)]
    exact Sym2.mem_mk_left _ _

def hexChain : List G.edgeSet := (List.finRange 6).map (hexEdge data center)

omit step in
theorem mem_hexChain (e : G.edgeSet) :
    e ∈ hexChain data center ↔ ∃ i, hexEdge data center i = e := by simp [hexChain]

theorem hexChain_connected (injective : Function.Injective (port data center)) :
    (hexChain data center).IsChain G.lineGraph.Adj := by
  have base : (List.finRange 6).IsChain (fun i j : Fin 6 => j = i+1) := by decide +kernel
  exact List.isChain_map_of_isChain (hexEdge data center)
    (fun i j h => by rw [h]; exact hex_adjacent data center step injective i) base

omit step in
private theorem before_edge_index : ∀ p : Fin 6, ∃ i : Fin 6,
    s(p,HexagonExcursionExchange.before p) = s(i,i+1) := by decide +kernel

theorem removed_before_is_hex (x y : V)
    (removed : TwoRegularMatchingCut.Removed (port data center) HexagonExcursionExchange.before x y) :
    ∃ i : Fin 6, s(x,y) = (center i).edge := by
  obtain ⟨p,h⟩ := removed
  obtain ⟨i,edge⟩ := before_edge_index p
  have actual : s(port data center p,port data center (HexagonExcursionExchange.before p)) =
      (center i).edge := by
    rw [FacialSixPortPlanarity.center_edge data center step i]
    exact congrArg (Sym2.map (port data center)) edge
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨i,actual⟩
  · exact ⟨i,(Sym2.eq_swap :
      s(port data center (HexagonExcursionExchange.before p),port data center p) =
        s(port data center p,port data center (HexagonExcursionExchange.before p))).trans actual⟩

theorem removed_of_hex_edge (localMate : Fin 6 → Fin 6) (i : Fin 6)
    (localEdge : localMate i = i+1) (x y : V) (same : s(x,y) = (center i).edge) :
    TwoRegularMatchingCut.Removed (port data center) localMate x y := by
  rw [FacialSixPortPlanarity.center_edge data center step i] at same
  rcases Sym2.eq_iff.mp same with h | h
  · exact ⟨i,Or.inl ⟨h.1,by simpa only [localEdge] using h.2⟩⟩
  · exact ⟨i,Or.inr ⟨h.2,by simpa only [localEdge] using h.1⟩⟩

variable (C : G.EdgeColoring (Fin 3)) (red blue purple : Fin 3)
  (pattern : ∀ i, C (hexEdge data center i) = if i.val % 2 = 0 then red else purple)

include pattern

omit step in
theorem hex_active (i : Fin 6) : C (hexEdge data center i) = red ∨
    C (hexEdge data center i) = purple := by
  rw [pattern i]
  split_ifs <;> tauto

omit step pattern [Fintype V] [DecidableRel G.Adj] in
private theorem incident_pair_saturated (e f g : G.edgeSet) (v : V)
    (ve : v ∈ e.val) (vf : v ∈ f.val) (vg : v ∈ g.val)
    (different : C e ≠ C f) (activeE : C e = red ∨ C e = purple)
    (activeF : C f = red ∨ C f = purple) (activeG : C g = red ∨ C g = purple) :
    g = e ∨ g = f := by
  by_cases ge : g = e
  · exact Or.inl ge
  by_cases gf : g = f
  · exact Or.inr gf
  have nge := C.valid (lineGraph_adj_iff_exists.mpr ⟨ge,v,vg,ve⟩)
  have ngf := C.valid (lineGraph_adj_iff_exists.mpr ⟨gf,v,vg,vf⟩)
  rcases activeE with he | he <;> rcases activeF with hf | hf <;>
    rcases activeG with hg | hg <;> simp_all

theorem hexChain_saturated (injective : Function.Injective (port data center))
    (e : G.edgeSet) (he : e ∈ hexChain data center) (f : G.edgeSet)
    (adjacent : G.lineGraph.Adj e f) (active : C f = red ∨ C f = purple) :
    f ∈ hexChain data center := by
  obtain ⟨i,rfl⟩ := (mem_hexChain data center e).mp he
  obtain ⟨_,v,hv,hf⟩ := lineGraph_adj_iff_exists.mp adjacent
  have ends : v = port data center i ∨ v = port data center (i+1) := by
    change v ∈ (center i).edge at hv
    rw [FacialSixPortPlanarity.center_edge data center step i] at hv
    simpa using hv
  obtain ⟨j,hj,different⟩ : ∃ j, v ∈ (hexEdge data center j).val ∧
      C (hexEdge data center i) ≠ C (hexEdge data center j) := by
    rcases ends with rfl | rfl
    · refine ⟨i-1,?_,?_⟩
      · change port data center i ∈ (center (i-1)).edge
        rw [FacialSixPortPlanarity.center_edge data center step (i-1),sub_add_cancel]
        exact Sym2.mem_mk_right _ _
      · have hadj := hex_adjacent data center step injective (i-1)
        simpa only [sub_add_cancel] using (C.valid hadj).symm
    · refine ⟨i+1,?_,C.valid (hex_adjacent data center step injective i)⟩
      change port data center (i+1) ∈ (center (i+1)).edge
      rw [FacialSixPortPlanarity.center_edge data center step (i+1)]
      exact Sym2.mem_mk_left _ _
  have cases := incident_pair_saturated C red purple
    (hexEdge data center i) (hexEdge data center j) f v hv hj hf different
    (hex_active data center C red purple pattern i)
    (hex_active data center C red purple pattern j) active
  rcases cases with rfl | rfl <;>
    exact (mem_hexChain data center _).mpr ⟨_,rfl⟩

/-- The literal hexagon transposition is one actual maximal-component
switch of the complete current edge colouring. -/
theorem exists_actual_hex_flip (injective : Function.Injective (port data center)) :
    ∃ next : G.EdgeColoring (Fin 3), G.EdgeKempeStep C next ∧
      ∀ e, next e = if e ∈ hexChain data center then Equiv.swap red purple (C e) else C e := by
  classical
  have rootActive : C (hexEdge data center 0) = red ∨ C (hexEdge data center 0) = purple :=
    hex_active data center C red purple pattern 0
  let K := (C.bicoloredSubgraph red purple).connectedComponentMk
    ⟨hexEdge data center 0,rootActive⟩
  refine ⟨C.swapOnKempeComponent red purple K,G.edgeKempeStep_swapOnKempeComponent C _ _ K,?_⟩
  intro e
  have checked := C.swap_apply_of_chain red purple K (hexChain data center)
    (hexChain_connected data center step injective)
    (fun f hf => by
      obtain ⟨i,rfl⟩ := (mem_hexChain data center f).mp hf
      exact hex_active data center C red purple pattern i)
    (hexChain_saturated data center step C red purple pattern injective)
    ((mem_hexChain data center _).mpr ⟨0,rfl⟩)
    (C.mem_kempeComponentSet_self rootActive) e
  by_cases member : e ∈ hexChain data center
  · simpa only [ite_eq_left member] using checked
  · simpa only [ite_eq_right member] using checked

theorem before_supported (p : Fin 6) :
    (CubicTwoColourGraph.graph C red blue).Adj
      (port data center p) (port data center (HexagonExcursionExchange.before p)) := by
  have arc (i : Fin 6) (even : i.val % 2 = 0) :
      (CubicTwoColourGraph.graph C red blue).Adj
        (port data center i) (port data center (i+1)) := by
    refine ⟨face_adj data center step i,Or.inl ?_⟩
    rw [face_edge data center step i,pattern i,ite_eq_left even]
  have a0 := arc 0 (by decide +kernel)
  have a2 := arc 2 (by decide +kernel)
  have a4 := arc 4 (by decide +kernel)
  fin_cases p
  · exact a0
  · exact a0.symm
  · exact a2
  · exact a2.symm
  · exact a4
  · exact a4.symm

def outside : SimpleGraph V :=
  TwoRegularMatchingCut.cut (CubicTwoColourGraph.graph C red blue) (port data center)
    HexagonExcursionExchange.before

instance : DecidableRel (outside data center C red blue).Adj := by
  dsimp [outside]
  infer_instance

theorem outside_avoids (red_purple : red ≠ purple) (blue_purple : blue ≠ purple) (i : Fin 6) :
    ¬(outside data center C red blue).Adj (port data center i) (port data center (i+1)) := by
  intro h
  by_cases even : i.val % 2 = 0
  · have localEdge : ∀ i : Fin 6, i.val % 2 = 0 → HexagonExcursionExchange.before i = i+1 := by
      decide +kernel
    apply h.2
    exact ⟨i,Or.inl ⟨rfl,by rw [localEdge i even]⟩⟩
  · obtain ⟨adj,active⟩ := h.1
    have same : (⟨s(port data center i,port data center (i+1)),adj⟩ : G.edgeSet) =
        hexEdge data center i := face_edge data center step i
    rw [same,pattern i,ite_eq_right even] at active
    exact active.elim (fun h => red_purple h.symm) (fun h => blue_purple h.symm)

theorem restore_before :
    SixPortComponentExchange.splice (outside data center C red blue) (port data center)
      HexagonExcursionExchange.before = CubicTwoColourGraph.graph C red blue := by
  ext x y
  constructor
  · rintro (h | ⟨_,p,h⟩)
    · exact h.1
    · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact before_supported data center step C red blue purple pattern p
      · exact (before_supported data center step C red blue purple pattern p).symm
  · intro h
    by_cases removed : TwoRegularMatchingCut.Removed (port data center)
        HexagonExcursionExchange.before x y
    · obtain ⟨p,hp⟩ := removed
      exact Or.inr ⟨h.choose.ne,p,hp⟩
    · exact Or.inl ⟨h,removed⟩

theorem matching_exists (cubic : ∀ v, G.degree v = 3)
    (injective : Function.Injective (port data center)) (red_blue : red ≠ blue) :
    ∃ mate : Fin 6 → Fin 6, Function.Involutive mate ∧ (∀ p, mate p ≠ p) ∧
      SixPortComponentExchange.OutsideMatching (outside data center C red blue)
        (port data center) mate := by
  have inv : Function.Involutive HexagonExcursionExchange.before := by
    unfold Function.Involutive
    decide +kernel
  have supported := before_supported data center step C red blue purple pattern
  have regular := CubicTwoColourGraph.degree_two C cubic red blue red_blue
  have degrees := TwoRegularMatchingCut.cut_degrees (CubicTwoColourGraph.graph C red blue)
    (port data center) HexagonExcursionExchange.before injective inv supported regular
  have endpoints := TwoRegularMatchingCut.cut_endpoints (CubicTwoColourGraph.graph C red blue)
    (port data center) HexagonExcursionExchange.before injective inv supported regular
  let mate := DegreeOneBoundaryMatching.mate (outside data center C red blue)
    (port data center) injective degrees endpoints
  exact ⟨mate,DegreeOneBoundaryMatching.mate_involutive _ _ _ _ _,
    DegreeOneBoundaryMatching.mate_ne _ _ _ _ _,
    DegreeOneBoundaryMatching.reachable_iff _ _ _ _ _⟩

variable (next : G.EdgeColoring (Fin 3))
  (flip : ∀ e, next e = if e ∈ hexChain data center then Equiv.swap red purple (C e) else C e)

include flip

omit step in
theorem flipped_hex (i : Fin 6) :
    next (hexEdge data center i) = if i.val % 2 = 0 then purple else red := by
  rw [flip,ite_eq_left ((mem_hexChain data center _).mpr ⟨i,rfl⟩),pattern i]
  split_ifs <;> simp

omit step pattern in
theorem flipped_outside (e : G.edgeSet) (outside : e ∉ hexChain data center) : next e = C e := by
  rw [flip,ite_eq_right outside]

theorem after_supported (p : Fin 6) :
    (CubicTwoColourGraph.graph next red blue).Adj
      (port data center p) (port data center (HexagonExcursionExchange.after p)) := by
  have arc (i : Fin 6) (odd : i.val % 2 ≠ 0) :
      (CubicTwoColourGraph.graph next red blue).Adj
        (port data center i) (port data center (i+1)) := by
    refine ⟨face_adj data center step i,Or.inl ?_⟩
    rw [face_edge data center step i,flipped_hex data center C red purple pattern next flip i,
      ite_eq_right odd]
  have a1 := arc 1 (by decide +kernel)
  have a3 := arc 3 (by decide +kernel)
  have a5 := arc 5 (by decide +kernel)
  fin_cases p
  · exact a5.symm
  · exact a1
  · exact a1.symm
  · exact a3
  · exact a3.symm
  · exact a5

/-- The new two-colour graph is exactly the splice after the actual
hexagon transposition. All unaffected edges remain present. -/
theorem graph_after (red_purple : red ≠ purple) (blue_purple : blue ≠ purple) :
    CubicTwoColourGraph.graph next red blue =
      SixPortComponentExchange.splice (outside data center C red blue) (port data center)
        HexagonExcursionExchange.after := by
  have before_even : ∀ i : Fin 6, i.val % 2 = 0 → HexagonExcursionExchange.before i = i+1 := by
    decide +kernel
  have after_odd : ∀ i : Fin 6, i.val % 2 ≠ 0 → HexagonExcursionExchange.after i = i+1 := by
    decide +kernel
  ext x y
  constructor
  · rintro ⟨source,active⟩
    let e : G.edgeSet := ⟨s(x,y),source⟩
    change next e = red ∨ next e = blue at active
    by_cases inside : e ∈ hexChain data center
    · obtain ⟨i,hi⟩ := (mem_hexChain data center e).mp inside
      have identity : s(x,y) = (center i).edge := (congrArg Subtype.val hi).symm
      rw [← hi,flipped_hex data center C red purple pattern next flip i] at active
      by_cases even : i.val % 2 = 0
      · rw [ite_eq_left even] at active
        exact False.elim (active.elim (fun h => red_purple h.symm) (fun h => blue_purple h.symm))
      · obtain ⟨p,hp⟩ := removed_of_hex_edge data center step HexagonExcursionExchange.after i
          (after_odd i even) x y identity
        exact Or.inr ⟨source.ne,p,hp⟩
    · have oldActive : C e = red ∨ C e = blue := by
        rwa [flipped_outside data center C red purple next flip e inside] at active
      refine Or.inl ⟨⟨source,oldActive⟩,?_⟩
      intro removed
      obtain ⟨i,hi⟩ := removed_before_is_hex data center step x y removed
      exact inside ((mem_hexChain data center e).mpr ⟨i,Subtype.ext hi.symm⟩)
  · rintro (outsideEdge | ⟨_,p,hp⟩)
    · obtain ⟨⟨source,active⟩,notRemoved⟩ := outsideEdge
      let e : G.edgeSet := ⟨s(x,y),source⟩
      change C e = red ∨ C e = blue at active
      have notInside : e ∉ hexChain data center := by
        intro inside
        obtain ⟨i,hi⟩ := (mem_hexChain data center e).mp inside
        have identity : s(x,y) = (center i).edge := (congrArg Subtype.val hi).symm
        rw [← hi,pattern i] at active
        by_cases even : i.val % 2 = 0
        · exact notRemoved (removed_of_hex_edge data center step HexagonExcursionExchange.before i
            (before_even i even) x y identity)
        · rw [ite_eq_right even] at active
          exact active.elim (fun h => red_purple h.symm) (fun h => blue_purple h.symm)
      refine ⟨source,?_⟩
      rw [flipped_outside data center C red purple next flip e notInside]
      exact active
    · rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact after_supported data center step C red blue purple pattern next flip p
      · exact (after_supported data center step C red blue purple pattern next flip p).symm

omit step pattern flip in
theorem cubic_degrees (cubic : data.toRotationSystem.IsCubic) (v : V) : G.degree v = 3 := by
  have h := cubic v
  change ({d : G.Dart | d.fst = v} : Finset G.Dart).card = 3 at h
  rw [G.dart_fst_fiber_card_eq_degree] at h
  exact h

omit flip in
/-- One actual current hexagon component switch strictly shrinks the
two-colour component whenever the three old arcs lie in one component.
Matching extraction and planar geometry are conclusions of the proof. -/
theorem physical_exchange
    (twoSided : OrbitFacesTwoSided data.toRotationSystem)
    (dual : (interiorDualGraph (orbitFaceBoundary data.toRotationSystem)
      (Finset.univ : Finset (OrbitFace data.toRotationSystem))).Connected)
    (connected : G.Connected) (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (cubic : data.toRotationSystem.IsCubic)
    (rotation : VertexRotationCyclic data.toRotationSystem)
    (injective : Function.Injective (port data center))
    (red_blue : red ≠ blue) (red_purple : red ≠ purple) (blue_purple : blue ≠ purple)
    (sameComponent : ∀ p q, (CubicTwoColourGraph.graph C red blue).Reachable
      (port data center p) (port data center q)) :
    ∃ next : G.EdgeColoring (Fin 3), G.EdgeKempeStep C next ∧
      (∀ e, next e = if e ∈ hexChain data center then Equiv.swap red purple (C e) else C e) ∧
      ∀ p : Fin 6, {x | (CubicTwoColourGraph.graph next red blue).Reachable (port data center p) x} ⊂
        {x | (CubicTwoColourGraph.graph C red blue).Reachable (port data center p) x} := by
  obtain ⟨mate,inv,moved,links⟩ := matching_exists data center step C red blue purple pattern
    (cubic_degrees data cubic) injective red_blue
  obtain ⟨next,move,formula⟩ := exists_actual_hex_flip data center step C red purple pattern injective
  refine ⟨next,move,formula,?_⟩
  have incl : outside data center C red blue ≤ G :=
    (TwoRegularMatchingCut.cut_le _ _ _).trans (CubicTwoColourGraph.le_graph C red blue)
  have avoids := outside_avoids data center step C red blue purple pattern red_purple blue_purple
  have oldConnected : ∀ p q,
      (SixPortComponentExchange.splice (outside data center C red blue) (port data center)
        HexagonExcursionExchange.before).Reachable (port data center p) (port data center q) := by
    rw [restore_before data center step C red blue purple pattern]
    exact sameComponent
  intro p
  rw [graph_after data center step C red blue purple pattern next formula red_purple blue_purple,
    ← restore_before data center step C red blue purple pattern]
  exact FacialSixPortPlanarity.embedded_component_strictly_shrinks data center step
    (outside data center C red blue) incl avoids twoSided dual connected sphere cubic rotation
      injective mate inv moved links oldConnected p

end Mettapedia.GraphTheory.FourColor.FacialHexagonColourExchange
