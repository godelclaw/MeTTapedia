import Mettapedia.GraphTheory.FourColor.FacialHexagonColourExchange
import Mettapedia.GraphTheory.Kempe.ComponentChoices
import Mettapedia.GraphTheory.Kempe.PairHistory
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mettapedia.GraphTheory.FourColor.EvenFaceRegionBipartition
import Mettapedia.GraphTheory.FourColor.GoertzelV24SimpleGraphRotationBridge
import Mettapedia.GraphTheory.FourColor.FacialHexagonExteriorExchange
import Mettapedia.GraphTheory.Kempe.HomProjection

/-! # Preparing a matching-alternating face by joint component choices

Three alternating edges of a facial hexagon have the passive colour. The
other three may have either of the remaining colours. In a bipartite facial
support, an actual component cannot require contradictory preparation
choices on those three edges. Switching the supplied whole components makes
the face bichromatic, then the existing facial switch flips its matching.

An even-faced region bounded by a whole component supplies the bipartition
from its spherical geometry. The resulting source and cut-open exterior
histories preserve every edge outside the region. The proof permits
arbitrary region sizes and component lengths; it has no colouring table.
A hexagon-only region is an explicit hypothesis in a fullerene application;
zero discharging charge does not supply it. Occurrence supply, strict
marked-side progress and universal L0 selection are not asserted.

The orientation obstruction behind preparation is classical; compare
Louis-Hadrien Robert, On edge-colorings of planar bicubic graphs,
Lemma 2.12, https://arxiv.org/abs/1312.0361. The argument here derives the
outside matching and its noncrossing property from the actual spherical
map, then transports complete shared colouring witnesses to the exterior.
-/

open _root_.SimpleGraph
namespace Mettapedia.GraphTheory.FourColor.FacialMatchingPreparation
set_option backward.isDefEq.respectTransparency false

variable {V α : Type*} [DecidableEq α] {G H : SimpleGraph V}

def tag (b : V → Bool) (C : G.EdgeColoring α) (r : α) (v : V) (e : G.edgeSet) : Bool :=
  Bool.xor (b v) (decide (C e = r))

private theorem tag_ne_of_incident (b : V → Bool) (C : G.EdgeColoring α) (r s : α)
    {v : V} {e f : G.edgeSet} (ev : v ∈ e.val) (fv : v ∈ f.val) (ne : e ≠ f)
    (ea : C e = r ∨ C e = s) (fa : C f = r ∨ C f = s) :
    tag b C r v e ≠ tag b C r v f := by
  have different := C.valid (lineGraph_adj_iff_exists.mpr ⟨ne,v,ev,fv⟩)
  cases hv : b v <;> rcases ea with ea | ea <;> rcases fa with fa | fa <;>
    simp_all [tag, ne_comm]

private theorem tag_ne_across (b : V → Bool) (C : G.EdgeColoring α) (r : α)
    {u v : V} (different : b u ≠ b v) (e : G.edgeSet) :
    tag b C r u e ≠ tag b C r v e := by
  cases hu : b u <;> cases hv : b v <;> simp_all [tag]

/-- Endpoint signs of an actual simple alternating path. The end edges
are retained rather than replacing them by marginal colour choices. -/
theorem endpoint_tags (b : V → Bool)
    (C : G.EdgeColoring α) (r s : α)
    (incl : H ≤ G) (active : ∀ {x y} (h : H.Adj x y), C ⟨s(x,y),incl h⟩ = r ∨
      C ⟨s(x,y),incl h⟩ = s)
    {u v : V} (p : H.Walk u v) (bip : ∀ {x y}, s(x,y) ∈ p.edges → b x ≠ b y) (trail : p.IsTrail)
    (e f : G.edgeSet) (ev : u ∈ e.val) (fv : v ∈ f.val)
    (ea : C e = r ∨ C e = s) (fa : C f = r ∨ C f = s)
    (enot : e.val ∉ p.edges) (fnot : f.val ∉ p.edges)
    (empty : p.Nil → e ≠ f) : tag b C r u e ≠ tag b C r v f := by
  induction p generalizing e with
  | nil => exact tag_ne_of_incident b C r s ev fv (empty (by simp)) ea fa
  | @cons u w v h p ih =>
      let first : G.edgeSet := ⟨s(u,w),incl h⟩
      have efirst : e ≠ first := by
        intro same
        exact enot (by simp [same,first])
      have begin := tag_ne_of_incident b C r s ev (Sym2.mem_mk_left u w) efirst ea (active h)
      have across := tag_ne_across b C r (u := u) (v := w) (bip (by simp)) first
      have same : tag b C r u e = tag b C r w first := by
        cases h₁ : tag b C r u e <;> cases h₂ : tag b C r u first <;>
          cases h₃ : tag b C r w first <;> simp_all
      rw [same]
      apply ih (fun mem => bip (by simp [mem])) trail.of_cons first (Sym2.mem_mk_right u w) fv (active h)
        ((Walk.isTrail_cons h p).mp trail).2
        (fun mem => fnot (by simp [mem]))
      intro _ same
      exact fnot (by simp [← same,first])

theorem endpoint_colours (b : V → Bool)
    (C : G.EdgeColoring α) (r s : α)
    (incl : H ≤ G) (active : ∀ {x y} (h : H.Adj x y), C ⟨s(x,y),incl h⟩ = r ∨
      C ⟨s(x,y),incl h⟩ = s)
    {u v : V} (p : H.Walk u v) (bip : ∀ {x y}, s(x,y) ∈ p.edges → b x ≠ b y) (trail : p.IsTrail)
    (e f : G.edgeSet) (ev : u ∈ e.val) (fv : v ∈ f.val)
    (ea : C e = r ∨ C e = s) (fa : C f = r ∨ C f = s)
    (enot : e.val ∉ p.edges) (fnot : f.val ∉ p.edges)
    (empty : p.Nil → e ≠ f) (opposite : b u ≠ b v) : C e = C f := by
  have tags := endpoint_tags b C r s incl active p bip trail e f ev fv ea fa enot fnot empty
  cases hu : b u <;> cases hv : b v <;>
    rcases ea with ea | ea <;> rcases fa with fa | fa <;> simp_all [tag]

theorem edge_endpoints_reachable (C : G.EdgeColoring (Fin 3)) (r s : Fin 3)
    (e : G.edgeSet) (active : C e = r ∨ C e = s)
    {u v : V} (hu : u ∈ e.val) (hv : v ∈ e.val) :
    (Mettapedia.GraphTheory.FourColor.CubicTwoColourGraph.graph C r s).Reachable u v := by
  obtain ⟨w,hw⟩ := Sym2.mem_iff_exists.mp hu
  have ends : v = u ∨ v = w := by simpa [hw] using hv
  rcases ends with rfl | rfl
  · exact .rfl
  · apply Adj.reachable
    have adj : G.Adj u v := by
      apply G.mem_edgeSet.mp
      simpa only [hw] using e.property
    exact ⟨adj,by simpa only [show (⟨s(u,v),adj⟩ : G.edgeSet) = e from Subtype.ext hw.symm] using active⟩

theorem component_vertices_reachable (C : G.EdgeColoring (Fin 3)) (r s : Fin 3)
    (K : (C.bicoloredSubgraph r s).ConnectedComponent)
    (e f : G.edgeSet) (he : e ∈ C.kempeComponentSet r s K)
    (hf : f ∈ C.kempeComponentSet r s K) {u v : V} (hu : u ∈ e.val) (hv : v ∈ f.val) :
    (Mettapedia.GraphTheory.FourColor.CubicTwoColourGraph.graph C r s).Reachable u v := by
  have ea := C.mem_bicoloredSet_of_mem_kempeComponentSet he
  let T := {f : G.edgeSet | ∀ v ∈ f.val,
    (Mettapedia.GraphTheory.FourColor.CubicTwoColourGraph.graph C r s).Reachable u v}
  have all := C.kempeComponentSet_subset_of_closed ea
    (show e ∈ T from fun _ h => edge_endpoints_reachable C r s e ea hu h)
    (show ∀ x y, x ∈ T → G.lineGraph.Adj x y → y ∈ C.bicoloredSet r s → y ∈ T from by
      intro x y hx adj active v hv
      obtain ⟨_,w,hwx,hwy⟩ := lineGraph_adj_iff_exists.mp adj
      exact (hx w hwx).trans (edge_endpoints_reachable C r s y active hwy hv))
  have same : K = (C.bicoloredSubgraph r s).connectedComponentMk ⟨e,ea⟩ := he.2.symm
  exact all (same ▸ hf) v hv

section Face
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24OrbitFaceTwoSided GoertzelV24OrbitFaceCurvatureBulk SimpleGraphDartRotation
open FacialHexagonColourExchange
open GoertzelV24HexagonPairingTargetAwareBoundary

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (data : Data G) (center : Fin 6 → data.toRotationSystem.D)
    (step : ∀ i, data.toRotationSystem.phi (center i) = center (i+1))
    (C : G.EdgeColoring (Fin 3)) (r b p : Fin 3)

local instance canonicalNeighbors (J : SimpleGraph V) [DecidableRel J.Adj] (v : V) :
    Fintype (J.neighborSet v) := Subtype.fintype _

include step

/-- The facial edges and every whole current two-colour component meeting
them. Unrelated components stay as isolated vertex labels. -/
def faceSupport : SimpleGraph V where
  Adj x y := ∃ h : G.Adj x y,
    ((C ⟨s(x,y),h⟩ = r ∨ C ⟨s(x,y),h⟩ = p) ∧
      ∃ i, (CubicTwoColourGraph.graph C r p).Reachable (port data center i) x) ∨
      ∃ i, (center i).edge = s(x,y)
  symm := ⟨by
    rintro x y ⟨h,a⟩
    refine ⟨h.symm,?_⟩
    rcases a with ⟨active,i,reach⟩ | ⟨i,eq⟩
    · exact Or.inl ⟨by simpa only [Sym2.eq_swap] using active, i,
        reach.trans (show (CubicTwoColourGraph.graph C r p).Reachable x y from Adj.reachable ⟨h,active⟩)⟩
    · exact Or.inr ⟨i,eq.trans Sym2.eq_swap⟩⟩
  loopless := ⟨by intro x h; exact h.choose.ne rfl⟩

noncomputable instance : DecidableRel (faceSupport data center C r p).Adj := Classical.decRel _

omit step in
theorem active_in_closure {x y : V} (h : (CubicTwoColourGraph.graph C r p).Adj x y)
    (reach : ∃ i, (CubicTwoColourGraph.graph C r p).Reachable (port data center i) x) :
    (faceSupport data center C r p).Adj x y := ⟨h.choose,Or.inl ⟨h.choose_spec,reach⟩⟩

theorem face_in_closure (i : Fin 6) :
    (faceSupport data center C r p).Adj (port data center i) (port data center (i+1)) :=
  ⟨face_adj data center step i,Or.inr ⟨i,FacialSixPortPlanarity.center_edge data center step i⟩⟩

omit step in
theorem closure_le : faceSupport data center C r p ≤ G := fun _ _ h => h.choose

def pairingIndex : Fin 6 → Fin 6 := ![0,0,2,2,4,4]
def pairedFaceEdge (i : Fin 6) : G.edgeSet := hexEdge data center (pairingIndex i)

theorem missing_incident (i : Fin 6) : port data center i ∈ (pairedFaceEdge data center i).val := by
  change port data center i ∈ (center (pairingIndex i)).edge
  rw [FacialSixPortPlanarity.center_edge data center step]
  fin_cases i <;> simp [pairingIndex]

theorem face_bipartition (B : (faceSupport data center C r p).Coloring Bool) (i : Fin 6) :
    B (port data center i) = if i.val % 2 = 0 then B (port data center 0) else !B (port data center 0) := by
  have next (j : Fin 6) : B (port data center (j+1)) = !B (port data center j) := by
    have different := B.valid (face_in_closure data center step C r p j)
    cases h₀ : B (port data center j) <;> cases h₁ : B (port data center (j+1)) <;> simp_all
  have n0 := next 0; have n1 := next 1; have n2 := next 2; have n3 := next 3; have n4 := next 4
  fin_cases i <;> simp_all

variable (pattern : ∀ i, if i.val % 2 = 0 then
    C (hexEdge data center i) = r ∨ C (hexEdge data center i) = p
    else C (hexEdge data center i) = b)

include pattern
omit step in
theorem missing_active (i : Fin 6) : C (pairedFaceEdge data center i) = r ∨ C (pairedFaceEdge data center i) = p := by
  have even : (pairingIndex i).val % 2 = 0 := by fin_cases i <;> decide +kernel
  simpa only [pairedFaceEdge,even,ite_true] using pattern (pairingIndex i)

theorem local_supported (i : Fin 6) :
    (CubicTwoColourGraph.graph C r p).Adj
      (port data center i) (port data center (HexagonExcursionExchange.before i)) := by
  have localIndex : ∀ i : Fin 6, s(i,HexagonExcursionExchange.before i) = s(pairingIndex i,pairingIndex i+1) := by
    decide +kernel
  have same : s(port data center i,port data center (HexagonExcursionExchange.before i)) =
      (pairedFaceEdge data center i).val := by
    change s(port data center i,port data center (HexagonExcursionExchange.before i)) = (center (pairingIndex i)).edge
    rw [FacialSixPortPlanarity.center_edge data center step]
    exact congrArg (Sym2.map (port data center)) (localIndex i)
  have adj : G.Adj (port data center i) (port data center (HexagonExcursionExchange.before i)) := by
    apply G.mem_edgeSet.mp
    rw [same]
    exact (pairedFaceEdge data center i).property
  exact ⟨adj,by
    have eq : (⟨s(port data center i,port data center (HexagonExcursionExchange.before i)),adj⟩ : G.edgeSet) =
        pairedFaceEdge data center i := Subtype.ext same
    simpa only [eq] using missing_active data center C r b p pattern i⟩

def cut := TwoRegularMatchingCut.cut (CubicTwoColourGraph.graph C r p)
  (port data center) HexagonExcursionExchange.before

instance : DecidableRel (cut data center C r p).Adj := by unfold cut; infer_instance

omit step pattern in
theorem cut_le : cut data center C r p ≤ G :=
  (TwoRegularMatchingCut.cut_le _ _ _).trans (CubicTwoColourGraph.le_graph C r p)

theorem restore : SixPortComponentExchange.splice (cut data center C r p)
    (port data center) HexagonExcursionExchange.before = CubicTwoColourGraph.graph C r p := by
  ext x y
  constructor
  · rintro (⟨h,_⟩ | ⟨_,i,edge⟩)
    · exact h
    · rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact local_supported data center step C r b p pattern i
      · exact (local_supported data center step C r b p pattern i).symm
  · intro h
    by_cases removed : TwoRegularMatchingCut.Removed (port data center) HexagonExcursionExchange.before x y
    · exact Or.inr ⟨h.ne,removed⟩
    · exact Or.inl ⟨h,removed⟩

theorem matching_exists (regular : ∀ v, (CubicTwoColourGraph.graph C r p).degree v = 2)
    (injective : Function.Injective (port data center)) :
    ∃ mate : Fin 6 → Fin 6, Function.Involutive mate ∧ (∀ i, mate i ≠ i) ∧
      SixPortComponentExchange.OutsideMatching (cut data center C r p) (port data center) mate := by
  have inv : Function.Involutive HexagonExcursionExchange.before := by unfold Function.Involutive; decide +kernel
  have supported := local_supported data center step C r b p pattern
  have degrees := TwoRegularMatchingCut.cut_degrees (CubicTwoColourGraph.graph C r p)
    (port data center) HexagonExcursionExchange.before injective inv supported regular
  have endpoints := TwoRegularMatchingCut.cut_endpoints (CubicTwoColourGraph.graph C r p)
    (port data center) HexagonExcursionExchange.before injective inv supported regular
  let mate := DegreeOneBoundaryMatching.mate (cut data center C r p) (port data center)
    injective degrees endpoints
  exact ⟨mate,DegreeOneBoundaryMatching.mate_involutive _ _ _ _ _,
    DegreeOneBoundaryMatching.mate_ne _ _ _ _ _,DegreeOneBoundaryMatching.reachable_iff _ _ _ _ _⟩

theorem cut_avoids (rb : r ≠ b) (pb : p ≠ b) (i : Fin 6) :
    ¬ (cut data center C r p).Adj (port data center i) (port data center (i+1)) := by
  intro h
  by_cases even : i.val % 2 = 0
  · have localEdge : ∀ i : Fin 6, i.val % 2 = 0 → HexagonExcursionExchange.before i = i+1 := by
      decide +kernel
    exact h.2 ⟨i,Or.inl ⟨rfl,by rw [localEdge i even]⟩⟩
  · obtain ⟨adj,active⟩ := h.1
    rw [face_edge data center step i] at active
    have blue : C (hexEdge data center i) = b := by simpa only [even,ite_false] using pattern i
    rw [blue] at active
    exact active.elim (fun h => rb h.symm) (fun h => pb h.symm)

omit pattern in
theorem missing_not_on_cut_walk {x y : V} (walk : (cut data center C r p).Walk x y) (i : Fin 6) :
    (pairedFaceEdge data center i).val ∉ walk.edges := by
  intro mem
  have incident : ∀ i : Fin 6,
      (pairedFaceEdge data center i).val = s(port data center i,port data center (HexagonExcursionExchange.before i)) := by
    intro i
    change (center (pairingIndex i)).edge = _
    rw [FacialSixPortPlanarity.center_edge data center step]
    have eq : ∀ i : Fin 6, s(pairingIndex i,pairingIndex i+1) = s(i,HexagonExcursionExchange.before i) := by decide +kernel
    exact congrArg (Sym2.map (port data center)) (eq i)
  have edgeMem : s(port data center i,port data center (HexagonExcursionExchange.before i)) ∈ walk.edges :=
    (incident i) ▸ mem
  exact (walk.adj_of_mem_edges edgeMem).2 ⟨i,Or.inl ⟨rfl,rfl⟩⟩

omit step pattern in
private theorem noncrossing_opposite (mate : Fin 6 → Fin 6) (full : L0RimCoclosure.FullMatching mate)
    (i : Fin 6) : (mate i).val % 2 ≠ i.val % 2 := by
  obtain ⟨k,rfl⟩ := L0RimCoclosure.full_matching_exhaustive mate full
  have check : ∀ (k : Fin 5) (i : Fin 6), (L0RimCoclosure.fullMate k i).val % 2 ≠ i.val % 2 := by
    decide +kernel
  exact check k i

theorem outside_colours (B : (faceSupport data center C r p).Coloring Bool)
    (injective : Function.Injective (port data center))
    (mate : Fin 6 → Fin 6) (full : L0RimCoclosure.FullMatching mate)
    (links : SixPortComponentExchange.OutsideMatching (cut data center C r p) (port data center) mate)
    (i : Fin 6) : C (pairedFaceEdge data center i) = C (pairedFaceEdge data center (mate i)) := by
  have reach := (links i (mate i)).mpr (Or.inr rfl)
  obtain ⟨walk,path⟩ := reach.exists_isPath
  have opposite : B (port data center i) ≠ B (port data center (mate i)) := by
    rw [face_bipartition data center step C r p B i,face_bipartition data center step C r p B (mate i)]
    have parity := noncrossing_opposite mate full i
    have bound₁ := Nat.mod_lt i.val (by decide : 0 < 2)
    have bound₂ := Nat.mod_lt (mate i).val (by decide : 0 < 2)
    cases h₀ : B (port data center 0) <;> split_ifs <;> simp_all
  have active : ∀ {x y} (h : (cut data center C r p).Adj x y),
      C ⟨s(x,y),cut_le data center C r p h⟩ = r ∨ C ⟨s(x,y),cut_le data center C r p h⟩ = p :=
    fun h => h.1.choose_spec
  have bipWalk : ∀ {x y}, s(x,y) ∈ walk.edges → B x ≠ B y := by
    intro x y mem
    have adj := walk.adj_of_mem_edges mem
    have hx := walk.fst_mem_support_of_mem_edges mem
    have reaches := ((walk.takeUntil x hx).mapLe (TwoRegularMatchingCut.cut_le _ _ _)).reachable
    exact B.valid (active_in_closure data center C r p adj.1 ⟨i,reaches⟩)
  apply endpoint_colours (H := cut data center C r p) B C r p (cut_le data center C r p) active walk bipWalk path.isTrail
    (pairedFaceEdge data center i) (pairedFaceEdge data center (mate i))
    (missing_incident data center step i) (missing_incident data center step (mate i))
    (missing_active data center C r b p pattern i) (missing_active data center C r b p pattern (mate i))
    (missing_not_on_cut_walk data center step C r p walk i)
    (missing_not_on_cut_walk data center step C r p walk (mate i)) _ opposite
  intro emptyPath
  exact ((full.2.1 i) (injective emptyPath.eq.symm)).elim

theorem primal_colours (B : (faceSupport data center C r p).Coloring Bool)
    (injective : Function.Injective (port data center))
    (mate : Fin 6 → Fin 6) (full : L0RimCoclosure.FullMatching mate)
    (links : SixPortComponentExchange.OutsideMatching (cut data center C r p) (port data center) mate)
    (i j : Fin 6) (reach : (CubicTwoColourGraph.graph C r p).Reachable
      (port data center i) (port data center j)) : C (pairedFaceEdge data center i) = C (pairedFaceEdge data center j) := by
  have h := (SixPortComponentExchange.terminal_reachable_iff (cut data center C r p)
    (port data center) mate links i j).mp
    (by rwa [restore data center step C r b p pattern])
  have localSame (k : Fin 6) : pairedFaceEdge data center (HexagonExcursionExchange.before k) = pairedFaceEdge data center k := by
    have indexSame : pairingIndex (HexagonExcursionExchange.before k) = pairingIndex k := by fin_cases k <;> decide +kernel
    simp only [pairedFaceEdge,indexSame]
  have stepLabel (k l : Fin 6) (edge : (HexagonExcursionExchange.joined mate).Adj k l) :
      C (pairedFaceEdge data center k) = C (pairedFaceEdge data center l) := by
    rcases edge.2 with h | h | h | h
    · rw [← h,localSame]
    · rw [← h,localSame]
    · rw [← h]
      exact outside_colours data center step C r b p pattern B injective mate full links k
    · rw [← h]
      exact (outside_colours data center step C r b p pattern B injective mate full links l).symm
  obtain ⟨walk⟩ := h
  clear reach
  induction walk with
  | nil => rfl
  | cons adj tail ih => exact (stepLabel _ _ adj).trans ih

variable
    (twoSided : OrbitFacesTwoSided data.toRotationSystem)
    (dual : (interiorDualGraph (orbitFaceBoundary data.toRotationSystem)
      (Finset.univ : Finset (OrbitFace data.toRotationSystem))).Connected)
    (connected : G.Connected) (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (cubic : data.toRotationSystem.IsCubic) (rotation : VertexRotationCyclic data.toRotationSystem)
    (injective : Function.Injective (port data center))
    (rb : r ≠ b) (pb : p ≠ b) (rp : r ≠ p)

include twoSided dual connected sphere cubic rotation injective rb pb rp

theorem face_component_colours (B : (faceSupport data center C r p).Coloring Bool)
    (K : (C.bicoloredSubgraph r p).ConnectedComponent) (i j : Fin 6)
    (hi : pairedFaceEdge data center i ∈ C.kempeComponentSet r p K)
    (hj : pairedFaceEdge data center j ∈ C.kempeComponentSet r p K) :
    C (pairedFaceEdge data center i) = C (pairedFaceEdge data center j) := by
  have regular := CubicTwoColourGraph.degree_two C (cubic_degrees data cubic) r p rp
  obtain ⟨mate,inv,moved,links⟩ := matching_exists data center step C r b p pattern regular injective
  have planar := FacialSixPortPlanarity.outside_matching_noncrossing data center step
    (cut data center C r p) (cut_le data center C r p) (cut_avoids data center step C r b p pattern rb pb)
    twoSided dual connected sphere cubic rotation injective mate inv links
  apply primal_colours data center step C r b p pattern B injective mate ⟨inv,moved,planar⟩ links
  exact component_vertices_reachable C r p K _ _ hi hj
    (missing_incident data center step i) (missing_incident data center step j)

noncomputable def prepare : G.EdgeColoring (Fin 3) := by
  classical
  exact _root_.SimpleGraph.KempeComponentChoices.choose C r p (fun K => decide (∃ i : Fin 6,
    C (pairedFaceEdge data center i) = p ∧ pairedFaceEdge data center i ∈ C.kempeComponentSet r p K))

theorem prepared_missing (B : (faceSupport data center C r p).Coloring Bool) (i : Fin 6) :
    prepare data center C r p (pairedFaceEdge data center i) = r := by
  classical
  let e := pairedFaceEdge data center i
  have active := missing_active data center C r b p pattern i
  let K := (C.bicoloredSubgraph r p).connectedComponentMk ⟨e,active⟩
  have mem : e ∈ C.kempeComponentSet r p K := C.mem_kempeComponentSet_self active
  rw [prepare,_root_.SimpleGraph.KempeComponentChoices.component_readback _ _ _ _ K mem]
  by_cases purple : C e = p
  · have chosen : (decide (∃ j : Fin 6, C (pairedFaceEdge data center j) = p ∧
        pairedFaceEdge data center j ∈ C.kempeComponentSet r p K)) = true := by
      exact decide_eq_true ⟨i,purple,mem⟩
    simp only [chosen,ite_true,purple,Equiv.swap_apply_right]
  · have red : C e = r := active.resolve_right purple
    have notChosen : (decide (∃ j : Fin 6, C (pairedFaceEdge data center j) = p ∧
        pairedFaceEdge data center j ∈ C.kempeComponentSet r p K)) = false := by
      apply decide_eq_false
      rintro ⟨j,colour,member⟩
      have coherent := face_component_colours data center step C r b p pattern twoSided dual
        connected sphere cubic rotation injective rb pb rp B K i j mem member
      exact rp (red.symm.trans (coherent.trans colour))
    simp only [notChosen,Bool.false_eq_true,ite_false]
    exact red

omit step pattern twoSided dual connected sphere cubic rotation injective rb pb rp in
theorem prepared_pointwise : ∀ e, prepare data center C r p e = C e ∨
    prepare data center C r p e = Equiv.swap r p (C e) :=
  _root_.SimpleGraph.KempeComponentChoices.pointwise _ _ _ _

omit step pattern twoSided dual connected sphere cubic rotation injective rp in
theorem prepared_passive (e : G.edgeSet) (blue : C e = b) : prepare data center C r p e = C e := by
  rcases prepared_pointwise data center C r p e with h | h
  · exact h
  · rw [h,blue]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm rb) (Ne.symm pb)

theorem prepared_pattern (B : (faceSupport data center C r p).Coloring Bool) (i : Fin 6) :
    prepare data center C r p (hexEdge data center i) = if i.val % 2 = 0 then r else b := by
  by_cases even : i.val % 2 = 0
  · have same : pairingIndex i = i := by fin_cases i <;> simp_all [pairingIndex]
    rw [ite_eq_left even]
    simpa only [pairedFaceEdge,same] using prepared_missing data center step C r b p pattern
      twoSided dual connected sphere cubic rotation injective rb pb rp B i
  · have blue : C (hexEdge data center i) = b := by simpa only [even,ite_false] using pattern i
    rw [ite_eq_right even,prepared_passive data center C r b p rb pb _ blue,blue]

omit step pattern twoSided dual connected sphere cubic rotation injective rp in
theorem preparation_history (fixedEdges : Set G.edgeSet) (passive : ∀ e ∈ fixedEdges, C e = b) :
    Relation.ReflTransGen (G.lineGraph.KempeStepAvoiding fixedEdges) C (prepare data center C r p) := by
  exact C.avoiding_of_pointwise_swap _ r p fixedEdges
    (fun e he => (prepared_passive data center C r b p rb pb e (passive e he)).symm)
    (prepared_pointwise data center C r p)

omit step pattern twoSided dual connected sphere cubic rotation injective rp in
theorem prepared_passive_iff (e : G.edgeSet) : prepare data center C r p e = b ↔ C e = b := by
  constructor
  · intro blue
    rcases prepared_pointwise data center C r p e with old | swapped
    · exact old.symm.trans blue
    · have h : Equiv.swap r p (C e) = b := swapped.symm.trans blue
      have fixed : Equiv.swap r p b = b := Equiv.swap_apply_of_ne_of_ne (Ne.symm rb) (Ne.symm pb)
      exact (Equiv.swap r p).injective (h.trans fixed.symm)
  · intro blue
    exact (prepared_passive data center C r b p rb pb e blue).trans blue

/-- A matching flip has a lift through genuine colourings. The preparation
chooses whole shared components, and every switch fixes the protected
exterior edges. Only the six face edges change passive membership. -/
theorem matching_flip (B : (faceSupport data center C r p).Coloring Bool)
    (fixedEdges : Set G.edgeSet) (fixed : ∀ e ∈ fixedEdges, prepare data center C r p e = C e)
    (disjoint : ∀ e ∈ fixedEdges, e ∉ hexChain data center) :
    ∃ next : G.EdgeColoring (Fin 3),
      Relation.ReflTransGen (G.lineGraph.KempeStepAvoiding fixedEdges) C next ∧
      G.EdgeKempeStep (prepare data center C r p) next ∧
      (∀ e, next e = if e ∈ hexChain data center then
        Equiv.swap r b (prepare data center C r p e) else prepare data center C r p e) ∧
      (∀ e, e ∉ hexChain data center → (next e = b ↔ C e = b)) ∧
      (∀ i, next (hexEdge data center i) = if i.val % 2 = 0 then b else r) := by
  classical
  let prepared := prepare data center C r p
  have shape := prepared_pattern data center step C r b p pattern twoSided dual connected
    sphere cubic rotation injective rb pb rp B
  obtain ⟨next,move,formula⟩ := exists_actual_hex_flip data center step prepared r b shape injective
  refine ⟨next,?_,move,formula,?_,?_⟩
  · have prepHistory := C.avoiding_of_pointwise_swap (prepare data center C r p) r p fixedEdges
      (fun e he => (fixed e he).symm) (prepared_pointwise data center C r p)
    apply prepHistory.trans
    apply prepared.avoiding_of_pointwise_swap next r b fixedEdges
    · intro e he
      rw [formula e,ite_eq_right (disjoint e he)]
    · intro e
      rw [formula e]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
  · intro e outside
    rw [formula e,ite_eq_right outside]
    exact prepared_passive_iff data center C r b p rb pb e
  · intro i
    rw [formula,ite_eq_left ((mem_hexChain data center _).mpr ⟨i,rfl⟩),shape i]
    split_ifs <;> simp

/-- The bipartite supply test is on the actual two-colour graph plus
the facial edges, rather than on the entire ambient map. -/
theorem preparation_or_odd_walk :
    (∃ next : G.EdgeColoring (Fin 3),
      Relation.ReflTransGen (G.lineGraph.KempeStepAvoiding {e | C e = b}) C next ∧
      ∀ i, next (hexEdge data center i) = if i.val % 2 = 0 then r else b) ∨
    (∃ v, ∃ walk : (faceSupport data center C r p).Walk v v, Odd walk.length) := by
  classical
  by_cases bip : (faceSupport data center C r p).Colorable 2
  · let B := (faceSupport data center C r p).recolorOfEquiv finTwoEquiv bip.some
    exact Or.inl ⟨prepare data center C r p,
      preparation_history data center C r b p rb pb _ (fun _ h => h),
      prepared_pattern data center step C r b p pattern twoSided dual connected
        sphere cubic rotation injective rb pb rp B⟩
  · change ¬ (faceSupport data center C r p).IsBipartite at bip
    rw [_root_.SimpleGraph.isBipartite_iff_forall_walk_even_length] at bip
    push Not at bip
    obtain ⟨v,walk,odd⟩ := bip
    exact Or.inr ⟨v,walk,odd⟩

open GoertzelV24RotationVertexCutProfile GoertzelV24SimpleGraphTaitBridge
open PhysicalForkCodeFaces PhysicalForkCodeCut FaceRegionDegree FaceRegionBoundary

noncomputable def rotationColour : data.toRotationSystem.EdgeColoring (Fin 3) :=
  .mk C (by
    intro e f adj
    exact C.valid (by rwa [toRotationSystem_edgeAdjacencyGraph_eq_lineGraph data] at adj))

omit pattern twoSided dual connected sphere injective rb pb rp in
/-- A closed two-colour shore contains every component from an internal
face. The entire current component is retained, including its closed arcs. -/
theorem closure_contained
    (A : Finset (OrbitFace data.toRotationSystem))
    (K : ((rotationColour data C).bicoloredSubgraph r p).ConnectedComponent)
    (boundary : ∀ d, data.toRotationSystem.edgeOf d ∈
      (rotationColour data C).kempeComponentSet r p K ↔ NestedKempeRegionExchange.Separates data.toRotationSystem A d)
    (faceInside : ∀ i, hexEdge data center i ∈ edges data.toRotationSystem A)
    {x y : V} (adj : (faceSupport data center C r p).Adj x y) :
    (⟨s(x,y),closure_le data center C r p adj⟩ : G.edgeSet) ∈ edges data.toRotationSystem A := by
  let RS := data.toRotationSystem
  let touched := PhysicalForkCodeCut.touched RS (edges RS A)
  have edge_touched (e : G.edgeSet) (inside : e ∈ edges RS A) (v : V) (ev : v ∈ e.val) : v ∈ touched := by
    obtain ⟨d,hd,based⟩ := RS.mem_endpoints_iff.mp
      ((mem_simpleGraphRotationSystem_endpoints_iff data e v).mpr ev)
    exact mem_touched.mpr ⟨d,based,by rwa [RS.mem_dartsOn.mp hd]⟩
  have force_inside {u v : V} (active : (CubicTwoColourGraph.graph C r p).Adj u v)
      (hu : u ∈ touched) : (⟨s(u,v),active.choose⟩ : G.edgeSet) ∈ edges RS A := by
    by_contra no
    let e : G.edgeSet := ⟨s(u,v),active.choose⟩
    obtain ⟨d,hd,based⟩ := RS.mem_endpoints_iff.mp
      ((mem_simpleGraphRotationSystem_endpoints_iff data e u).mpr (Sym2.mem_mk_left _ _))
    have same : RS.edgeOf d = e := RS.mem_dartsOn.mp hd
    have notTouched := NestedKempeRegionExchange.outside_active_untouched
      (cubic3_of RS cubic rotation) (rotationColour data C) r p K A boundary d
      (by simpa only [same] using no)
      (by
        change C (RS.edgeOf d) = r ∨ C (RS.edgeOf d) = p
        rw [same]
        exact active.choose_spec)
    exact notTouched (by simpa only [based] using hu)
  have carries {u v : V} (walk : (CubicTwoColourGraph.graph C r p).Walk u v) :
      u ∈ touched → v ∈ touched := by
    induction walk with
    | nil => exact id
    | @cons u v w h tail ih =>
      exact fun hu => ih (edge_touched _ (force_inside h hu) v (Sym2.mem_mk_right _ _))
  have face_touched (i : Fin 6) : port data center i ∈ touched := by
    apply edge_touched (hexEdge data center i) (faceInside i)
    change port data center i ∈ (center i).edge
    rw [FacialSixPortPlanarity.center_edge data center step i]
    exact Sym2.mem_mk_left _ _
  obtain ⟨h,(⟨active,i,reach⟩ | ⟨i,same⟩)⟩ := adj
  · obtain ⟨walk⟩ := reach
    exact force_inside ⟨h,active⟩ (carries walk (face_touched i))
  · have identity : (⟨s(x,y),h⟩ : G.edgeSet) = hexEdge data center i := Subtype.ext same.symm
    exact identity ▸ faceInside i

omit pattern twoSided dual connected sphere cubic rotation injective rb pb rp in
theorem preparation_supported (e : G.edgeSet)
    (outside : e.val ∉ (faceSupport data center C r p).edgeSet) : prepare data center C r p e = C e := by
  classical
  rw [prepare,_root_.SimpleGraph.KempeComponentChoices.apply]
  apply ite_eq_right
  rintro ⟨K,chosen,member⟩
  obtain ⟨i,_,faceMember⟩ := of_decide_eq_true chosen
  have active := C.mem_bicoloredSet_of_mem_kempeComponentSet member
  let d := GoertzelV24RotationCycleSpace.chosenDart data.toRotationSystem e
  have ed : e.val = s(d.fst,d.snd) := congrArg Subtype.val
    (GoertzelV24RotationCycleSpace.chosenDart_edgeOf data.toRotationSystem e).symm
  have hu : d.fst ∈ e.val := by rw [ed]; exact Sym2.mem_mk_left _ _
  have graphEdge : (CubicTwoColourGraph.graph C r p).Adj d.fst d.snd := by
    have adj : G.Adj d.fst d.snd := by
      apply G.mem_edgeSet.mp
      simpa only [ed] using e.property
    refine ⟨adj,?_⟩
    have same : (⟨s(d.fst,d.snd),adj⟩ : G.edgeSet) = e := Subtype.ext ed.symm
    simpa only [same] using active
  have reach := component_vertices_reachable C r p K (pairedFaceEdge data center i) e faceMember member
    (missing_incident data center step i)
    hu
  exact outside (by
    rw [ed]
    exact (faceSupport data center C r p).mem_edgeSet.mpr
      (active_in_closure data center C r p graphEdge ⟨i,reach⟩))

/-- Even facial geometry supplies the preparation and its exact protected
exterior. No Kempe choice, orientation, or bipartition is an input. -/
theorem even_region_matching_flip
    (A : Finset (OrbitFace data.toRotationSystem))
    (outside : ((RotationFaceDual.graph data.toRotationSystem).induce {f | f ∉ A}).Connected)
    (evenFaces : ∀ f ∈ A, Even (orbitFaceDarts data.toRotationSystem f).card)
    (K : ((rotationColour data C).bicoloredSubgraph r p).ConnectedComponent)
    (boundary : ∀ d, data.toRotationSystem.edgeOf d ∈
      (rotationColour data C).kempeComponentSet r p K ↔ NestedKempeRegionExchange.Separates data.toRotationSystem A d)
    (faceInside : ∀ i, hexEdge data center i ∈ edges data.toRotationSystem A) :
    ∃ next : G.EdgeColoring (Fin 3),
      Relation.ReflTransGen (G.lineGraph.KempeStepAvoiding {e | e ∉ edges data.toRotationSystem A}) C next ∧
      G.EdgeKempeStep (prepare data center C r p) next ∧
      (∀ e, next e = if e ∈ hexChain data center then
        Equiv.swap r b (prepare data center C r p e) else prepare data center C r p e) ∧
      (∀ e, e ∉ hexChain data center → (next e = b ↔ C e = b)) ∧
      (∀ i, next (hexEdge data center i) = if i.val % 2 = 0 then b else r) := by
  classical
  have carrier := fun {x y : V} (h : (faceSupport data center C r p).Adj x y) =>
    closure_contained data center step C r p cubic rotation A K boundary faceInside h
  have bip := EvenFaceRegionBipartition.colorable data dual connected sphere.euler A outside evenFaces
    (closure_le data center C r p) carrier
  let B := (faceSupport data center C r p).recolorOfEquiv finTwoEquiv bip.some
  have fixed (e : G.edgeSet) (no : e ∉ edges data.toRotationSystem A) : prepare data center C r p e = C e := by
    apply preparation_supported data center step C r p e
    intro mem
    let d := GoertzelV24RotationCycleSpace.chosenDart data.toRotationSystem e
    have eq : e.val = s(d.fst,d.snd) := congrArg Subtype.val
      (GoertzelV24RotationCycleSpace.chosenDart_edgeOf data.toRotationSystem e).symm
    have adj := (faceSupport data center C r p).mem_edgeSet.mp (eq ▸ mem)
    have same : (⟨s(d.fst,d.snd),closure_le data center C r p adj⟩ : G.edgeSet) = e := Subtype.ext eq.symm
    exact no (same ▸ carrier adj)
  apply matching_flip data center step C r b p pattern twoSided dual connected sphere cubic rotation
    injective rb pb rp B _ fixed
  intro e no mem
  obtain ⟨i,rfl⟩ := (mem_hexChain data center e).mp mem
  exact no (faceInside i)

/-- Cutting away another piece preserves the same complete colouring
witnesses. A source component may split; its restriction is still a
physical exterior history, with every edge outside the region protected. -/
theorem even_region_exterior_matching_flip
    (A : Finset (OrbitFace data.toRotationSystem))
    (outside : ((RotationFaceDual.graph data.toRotationSystem).induce {f | f ∉ A}).Connected)
    (evenFaces : ∀ f ∈ A, Even (orbitFaceDarts data.toRotationSystem f).card)
    (K : ((rotationColour data C).bicoloredSubgraph r p).ConnectedComponent)
    (boundary : ∀ d, data.toRotationSystem.edgeOf d ∈
      (rotationColour data C).kempeComponentSet r p K ↔ NestedKempeRegionExchange.Separates data.toRotationSystem A d)
    (faceInside : ∀ i, hexEdge data center i ∈ edges data.toRotationSystem A)
    (retained : Set V)
    (kept : ∀ e ∈ edges data.toRotationSystem A, ∀ v ∈ e.val, v ∈ retained) :
    ∃ next : G.EdgeColoring (Fin 3),
      Relation.ReflTransGen
        ((FacialHexagonExteriorExchange.exteriorLineGraph G retained).KempeStepAvoiding
          {e | e ∉ edges data.toRotationSystem A})
        (FacialHexagonExteriorExchange.restrict C retained)
        (FacialHexagonExteriorExchange.restrict next retained) ∧
      (∀ e v, v ∈ e.val → v ∉ retained → next e = C e) ∧
      (∀ e, e ∉ hexChain data center → (next e = b ↔ C e = b)) ∧
      (∀ i, next (hexEdge data center i) = if i.val % 2 = 0 then b else r) := by
  obtain ⟨next,history,_,_,unchanged,flipped⟩ := even_region_matching_flip data center step C r b p
    pattern twoSided dual connected sphere cubic rotation injective rb pb rp
    A outside evenFaces K boundary faceInside
  refine ⟨next,_root_.SimpleGraph.kempe_path_comp
    (.ofLE (FacialHexagonExteriorExchange.exterior_le retained)) history,?_,unchanged,flipped⟩
  intro e v ev removed
  have no : e ∉ edges data.toRotationSystem A := fun h => removed (kept e h v ev)
  exact congrFun (_root_.SimpleGraph.reflTransGen_kempeStepAvoiding_boundaryWord history) ⟨e,no⟩

end Face
end Mettapedia.GraphTheory.FourColor.FacialMatchingPreparation
