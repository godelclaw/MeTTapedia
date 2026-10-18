import Mettapedia.GraphTheory.FourColor.CubicPairDeletionConnectivity
import Mettapedia.GraphTheory.FourColor.PartialCubicDartNormalForm
import Mettapedia.GraphTheory.FourColor.FullereneL0Geometry
import Mettapedia.GraphTheory.FourColor.GoertzelV24RotationSystemPrimalGraphBacking
import Mettapedia.GraphTheory.FourColor.RotationSystemExactTransport
import Mettapedia.GraphTheory.FourColor.OpenTangleExteriorCutTransfer

/-! # Connected exterior supplied by the original adjacent-pentagon geometry

The literal six-port patch cannot have a singleton exterior component in a
simple graph without triangles or four-cycles. Every exterior component
therefore has at least two vertices. Two different components spend at most
six outgoing edges; one would have at most three, forcing cycles on both
sides and contradicting the original graph's cyclic connectivity.
-/

namespace Mettapedia.GraphTheory.FourColor.L0ExteriorConnectivity

open _root_.SimpleGraph
open GoertzelV24OpenTangleComposition GoertzelV24CompositeSeamMultigraph
open GoertzelV24BoundaryEssentialGluing GoertzelV24BoundaryEssentialGluing.Multigraph
open GoertzelV24FaceDualConnectedness GoertzelV24CubicSmallBoundaryCycle
open GoertzelV24TwoEdgeCutMinimality FullereneL0Geometry
open PartialCubicDartSeparation.Realization

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  (O : OpenTangleData V I (Fin 6))

abbrev expanded := O.composeRotationSystem pentagons (Equiv.refl (Fin 6))
abbrev graph := rotationPrimalGraph (expanded O)

def exteriorGraph : SimpleGraph V := (graph O).comap Sum.inl

local instance graphAdj : DecidableRel (graph O).Adj := Classical.decRel _
local instance exteriorAdj : DecidableRel (exteriorGraph O).Adj := Classical.decRel _

theorem exterior_adj_iff (u v : V) :
    (exteriorGraph O).Adj u v ↔
      ∃ i : I, O.interiorVert i = u ∧ O.interiorVert (O.interiorAlpha i) = v := by
  constructor
  · rintro ⟨d, first, second⟩
    obtain ⟨x, rfl⟩ := composeDartEquiv.surjective d
    rcases x with (i | p) | (j | p)
    · exact ⟨i, Sum.inl.inj first, Sum.inl.inj second⟩
    · cases second
    · cases first
    · cases first
  · rintro ⟨i, first, second⟩
    exact ⟨composeDartEquiv (.inl (.inl i)), congrArg Sum.inl first,
      congrArg Sum.inl second⟩

theorem seam_adj_iff (u : V) (w : Fin 8) :
    (graph O).Adj (Sum.inl u) (Sum.inr w) ↔
      ∃ p : Fin 6, O.boundaryVert p = u ∧ pentagons.boundaryVert p = w := by
  constructor
  · rintro ⟨d, first, second⟩
    obtain ⟨x, rfl⟩ := composeDartEquiv.surjective d
    rcases x with (i | p) | (j | p)
    · cases second
    · exact ⟨p, Sum.inl.inj first, Sum.inr.inj second⟩
    · cases first
    · cases first
  · rintro ⟨p, first, second⟩
    exact ⟨composeDartEquiv (.inl (.inr p)), congrArg Sum.inl first,
      congrArg Sum.inr second⟩

def coreAdj (u v : Fin 8) : Prop :=
  ∃ i : FullereneL0ColourContract.NewI,
    pentagons.interiorVert i = u ∧
      pentagons.interiorVert (pentagons.interiorAlpha i) = v

instance coreAdjDecidable (u v : Fin 8) : Decidable (coreAdj u v) := by
  unfold coreAdj
  infer_instance

theorem core_adj {u v : Fin 8} (adjacent : coreAdj u v) :
    (graph O).Adj (Sum.inr u) (Sum.inr v) := by
  obtain ⟨i, first, second⟩ := adjacent
  exact ⟨composeDartEquiv (.inr (.inl i)), congrArg Sum.inr first,
    congrArg Sum.inr second⟩

theorem core_port_injective : Function.Injective pentagons.boundaryVert := by
  decide +kernel

/-- Among three distinct port owners in the eight-cycle with its central
chord, two have core distance at most two. -/
theorem core_port_packing : ∀ S : Finset (Fin 6),
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      ¬ coreAdj (pentagons.boundaryVert p) (pentagons.boundaryVert q) ∧
      ¬ ∃ z, coreAdj (pentagons.boundaryVert p) z ∧
        coreAdj z (pentagons.boundaryVert q)) → S.card ≤ 2 := by
  decide +kernel

def portsAt (v : V) : Finset (Fin 6) :=
  Finset.univ.filter (fun p => O.boundaryVert p = v)

theorem portsAt_card_le_two (triangles : TriangleFree (G := graph O))
    (squares : FourCycleFree (G := graph O)) (v : V) :
    (portsAt O v).card ≤ 2 := by
  apply core_port_packing
  intro p hp q hq different
  have first : O.boundaryVert p = v := (Finset.mem_filter.mp hp).2
  have second : O.boundaryVert q = v := (Finset.mem_filter.mp hq).2
  have a := (seam_adj_iff O v _).mpr ⟨p, first, rfl⟩
  have b := (seam_adj_iff O v _).mpr ⟨q, second, rfl⟩
  constructor
  · intro short
    exact triangles _ _ _ a (core_adj O short) b.symm
  · rintro ⟨z, az, zb⟩
    apply squares _ _ _ _ a (core_adj O az) (core_adj O zb) b.symm
    · intro impossible
      cases impossible
    · exact fun equal => different (core_port_injective (Sum.inr.inj equal))

theorem exterior_neighbour (regular : (graph O).IsRegularOfDegree 3)
    (triangles : TriangleFree (G := graph O))
    (squares : FourCycleFree (G := graph O)) (v : V) :
    ∃ w, (exteriorGraph O).Adj v w := by
  by_contra none
  have noAdjacent : ∀ w, ¬ (exteriorGraph O).Adj v w := by simpa using none
  have contained : (graph O).neighborFinset (Sum.inl v) ⊆
      (portsAt O v).image (fun p => (Sum.inr (pentagons.boundaryVert p) : V ⊕ Fin 8)) := by
    intro w hw
    have adjacent := (mem_neighborFinset _ _ _).mp hw
    cases w with
    | inl u => exact (noAdjacent u adjacent).elim
    | inr w =>
      obtain ⟨p, first, second⟩ := (seam_adj_iff O v w).mp adjacent
      exact Finset.mem_image.mpr ⟨p, by simp [portsAt, first], congrArg Sum.inr second⟩
  have bound := (Finset.card_le_card contained).trans (Finset.card_image_le)
  rw [card_neighborFinset_eq_degree, regular.degree_eq] at bound
  have small := portsAt_card_le_two O triangles squares v
  omega

/-- An actual exterior component, viewed as a shore of the original map. -/
def componentSide (c : (exteriorGraph O).ConnectedComponent) : V ⊕ Fin 8 → Prop
  | .inl v => v ∈ c.supp
  | .inr _ => False

def componentVertices (c : (exteriorGraph O).ConnectedComponent) : Finset V :=
  Finset.univ.filter (fun v => v ∈ c.supp)

theorem component_internal_cut_zero (c : (exteriorGraph O).ConnectedComponent) :
    BoundarySmallCutProfile.cutSize (sideMultigraph O)
      (fun v => decide (v ∈ componentVertices O c)) = 0 := by
  unfold BoundarySmallCutProfile.cutSize
  apply Finset.sum_eq_zero
  intro e _
  have adjacent : (exteriorGraph O).Adj ((sideMultigraph O).fst e) ((sideMultigraph O).snd e) :=
    (exterior_adj_iff O _ _).mpr ⟨e.2.choose, rfl, rfl⟩
  have same := c.mem_supp_congr_adj adjacent
  simp only [componentVertices, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases first : (sideMultigraph O).fst e ∈ c.supp
  · have second := same.mp first
    simp only [first, second, decide_true, ite_true]
  · have second : (sideMultigraph O).snd e ∉ c.supp := fun member => first (same.mpr member)
    simp only [first, second, decide_false, ite_true]

/-- The previously proved cut-transfer formula identifies the whole original
component boundary with exactly the seam ports belonging to that component. -/
theorem component_boundary_card (c : (exteriorGraph O).ConnectedComponent) :
    ((expanded O).vertexSideEdgeBoundary
      ((componentVertices O c).image (Sum.inl : V → V ⊕ Fin 8))).card =
      (Finset.univ.filter (fun p : Fin 6 => O.boundaryVert p ∈ c.supp)).card := by
  rw [OpenTangleExteriorCutTransfer.exterior_boundary_card,
    component_internal_cut_zero]
  simp [componentVertices]

theorem componentSide_mem (c : (exteriorGraph O).ConnectedComponent)
    {x : V ⊕ Fin 8} (member : componentSide O c x) :
    ∃ v, x = Sum.inl v ∧ v ∈ c.supp := by
  cases x with
  | inl v => exact ⟨v, rfl, member⟩
  | inr w => exact member.elim

/-- Every outgoing component dart is one of the six actual seam darts. -/
theorem crossing_port_exists (c : (exteriorGraph O).ConnectedComponent)
    (d : CrossingSideDart (graph O) (componentSide O c)) :
    ∃ p : Fin 6, d.1.fst = Sum.inl (O.boundaryVert p) ∧
      d.1.snd = Sum.inr (pentagons.boundaryVert p) := by
  obtain ⟨u, first, member⟩ := componentSide_mem O c d.2.1
  have last : ∃ w : Fin 8, d.1.snd = Sum.inr w := by
    cases equality : d.1.snd with
    | inr w => exact ⟨w, rfl⟩
    | inl v =>
      have adjacent : (exteriorGraph O).Adj u v := by
        change (graph O).Adj (Sum.inl u) (Sum.inl v)
        simpa only [first, equality] using d.1.adj
      exact (d.2.2 (by
        simpa only [equality, componentSide] using c.mem_supp_of_adj_mem_supp member adjacent)).elim
  obtain ⟨w, second⟩ := last
  obtain ⟨p, pfirst, psecond⟩ := (seam_adj_iff O u w).mp
    (by simpa only [first, second] using d.1.adj)
  exact ⟨p, first.trans (congrArg Sum.inl pfirst.symm),
    second.trans (congrArg Sum.inr psecond.symm)⟩

def crossingPort (c : (exteriorGraph O).ConnectedComponent)
    (d : CrossingSideDart (graph O) (componentSide O c)) : Fin 6 :=
  (crossing_port_exists O c d).choose

theorem crossingPort_ends (c : (exteriorGraph O).ConnectedComponent)
    (d : CrossingSideDart (graph O) (componentSide O c)) :
    d.1.fst = Sum.inl (O.boundaryVert (crossingPort O c d)) ∧
      d.1.snd = Sum.inr (pentagons.boundaryVert (crossingPort O c d)) :=
  (crossing_port_exists O c d).choose_spec

theorem crossingPort_injective (c : (exteriorGraph O).ConnectedComponent) :
    Function.Injective (crossingPort O c) := by
  intro d e equal
  apply Subtype.ext
  apply SimpleGraph.Dart.ext
  exact Prod.ext
    ((crossingPort_ends O c d).1.trans ((congrArg
      (fun p => Sum.inl (O.boundaryVert p)) equal).trans (crossingPort_ends O c e).1.symm))
    ((crossingPort_ends O c d).2.trans ((congrArg
      (fun p => Sum.inr (pentagons.boundaryVert p)) equal).trans (crossingPort_ends O c e).2.symm))

theorem different_component_ports {c e : (exteriorGraph O).ConnectedComponent}
    (different : c ≠ e)
    (d : CrossingSideDart (graph O) (componentSide O c))
    (f : CrossingSideDart (graph O) (componentSide O e)) :
    crossingPort O c d ≠ crossingPort O e f := by
  intro equal
  have same : d.1.fst = f.1.fst := (crossingPort_ends O c d).1.trans
    ((congrArg (fun p => Sum.inl (O.boundaryVert p)) equal).trans
      (crossingPort_ends O e f).1.symm)
  obtain ⟨v, first, member⟩ := componentSide_mem O c d.2.1
  have other : v ∈ e.supp := by
    have := f.2.1
    simpa only [← same, first, componentSide] using this
  exact different (ConnectedComponent.eq_of_common_vertex member other)

/-- Two distinct components cannot spend the same original seam edge. -/
theorem two_component_crossing_le_six {c e : (exteriorGraph O).ConnectedComponent}
    (different : c ≠ e) :
    Fintype.card (CrossingSideDart (graph O) (componentSide O c)) +
      Fintype.card (CrossingSideDart (graph O) (componentSide O e)) ≤ 6 := by
  have injective := (crossingPort_injective O c).sumElim
    (crossingPort_injective O e) (different_component_ports O different)
  have bound := Fintype.card_le_of_injective
    (Sum.elim (crossingPort O c) (crossingPort O e)) injective
  simpa only [Fintype.card_sum, Fintype.card_fin] using bound

private theorem two_le_side_card {W : Type} [Fintype W] [DecidableEq W]
    (side : W → Prop) {x y : W} (hx : side x) (hy : side y) (different : x ≠ y) :
    2 ≤ Nat.card {v : W // side v} := by
  have subset : ({x, y} : Finset W) ⊆ Finset.univ.filter side := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [hx, hy]
  have count := Finset.card_le_card subset
  rw [Nat.card_eq_fintype_card]
  simpa only [Finset.card_pair different, Fintype.card_subtype] using count

theorem component_has_two_vertices (regular : (graph O).IsRegularOfDegree 3)
    (triangles : TriangleFree (G := graph O))
    (squares : FourCycleFree (G := graph O))
    (c : (exteriorGraph O).ConnectedComponent) :
    2 ≤ Nat.card {v : V ⊕ Fin 8 // componentSide O c v} := by
  obtain ⟨v, member⟩ := c.nonempty_supp
  obtain ⟨w, adjacent⟩ := exterior_neighbour O regular triangles squares v
  have other := c.mem_supp_of_adj_mem_supp member adjacent
  exact two_le_side_card (componentSide O c) (x := Sum.inl v) (y := Sum.inl w) member other
    (fun same => adjacent.ne (Sum.inl.inj same))

/-- The only possible small component shore is excluded by original cubic
degree counting and cyclic connectivity; no smaller-map admission is used. -/
theorem exteriorGraph_connected (regular : (graph O).IsRegularOfDegree 3)
    (triangles : TriangleFree (G := graph O))
    (squares : FourCycleFree (G := graph O))
    (cyclic : CyclicallyFiveEdgeConnected (graph O)) :
    (exteriorGraph O).Connected := by
  let : Nonempty V := ⟨O.boundaryVert 0⟩
  by_contra disconnected
  have notPreconnected : ¬ (exteriorGraph O).Preconnected :=
    fun pre => disconnected ⟨pre⟩
  simp only [SimpleGraph.Preconnected, not_forall] at notPreconnected
  obtain ⟨x, y, separated⟩ := notPreconnected
  let c := (exteriorGraph O).connectedComponentMk x
  let e := (exteriorGraph O).connectedComponentMk y
  have different : c ≠ e := fun equal => separated (ConnectedComponent.exact equal)
  have bound := two_component_crossing_le_six O different
  have small :
      Fintype.card (CrossingSideDart (graph O) (componentSide O c)) ≤ 3 ∨
      Fintype.card (CrossingSideDart (graph O) (componentSide O e)) ≤ 3 := by omega
  have exclude : ∀ z : (exteriorGraph O).ConnectedComponent,
      Fintype.card (CrossingSideDart (graph O) (componentSide O z)) ≤ 3 → False := by
    intro z width
    let side := componentSide O z
    have inner := CubicPairDeletionConnectivity.hasCycleOnSide_of_two_le_card_of_crossing_le_three
      (graph O) regular side (component_has_two_vertices O regular triangles squares z) width
    have complementTwo : 2 ≤ Nat.card {v : V ⊕ Fin 8 // ¬ side v} :=
      two_le_side_card (fun v => ¬ side v)
        (x := Sum.inr 0) (y := Sum.inr 1) (by simp [side, componentSide])
        (by simp [side, componentSide]) (fun same =>
          (by decide : (0 : Fin 8) ≠ 1) (Sum.inr.inj same))
    have reverse : Fintype.card (CrossingSideDart (graph O) (fun v => ¬ side v)) =
        Fintype.card (CrossingSideDart (graph O) side) := by
      apply Fintype.card_congr
      exact
        { toFun := fun d => ⟨d.1.symm, by simpa using d.2.2, d.2.1⟩
          invFun := fun d => ⟨d.1.symm, d.2.2, by simpa using d.2.1⟩
          left_inv := fun d => by apply Subtype.ext; simp
          right_inv := fun d => by apply Subtype.ext; simp }
    have outer := CubicPairDeletionConnectivity.hasCycleOnSide_of_two_le_card_of_crossing_le_three
      (graph O) regular (fun v => ¬ side v) complementTwo (reverse.trans_le width)
    let cut : SmallCyclicEdgeCut (graph O) :=
      { edgeCut := crossingEdgeFinset (graph O) side
        side := side
        hcut_eq := mem_crossingEdgeFinset_iff side
        hcard_le_four := by
          rw [card_crossingEdgeFinset_eq_card_crossingSideDart]
          exact width.trans (by decide)
        hinside_cycle := inner
        houtside_cycle := outer }
    have large := cyclic cut
    have count : cut.edgeCut.card ≤ 3 := by
      change (crossingEdgeFinset (graph O) side).card ≤ 3
      rwa [card_crossingEdgeFinset_eq_card_crossingSideDart]
    omega
  exact small.elim (exclude c) (exclude e)

/-- The simple exterior graph and the tangle's retained edge identifiers
induce the same reachability. -/
theorem sideReach_of_exterior_reachable {u v : V}
    (reachable : (exteriorGraph O).Reachable u v) :
    (sideMultigraph O).Reach u v := by
  obtain ⟨walk⟩ := reachable
  induction walk with
  | nil => exact .refl
  | cons adjacent _ ih =>
    obtain ⟨i, first, second⟩ := (exterior_adj_iff O _ _).mp adjacent
    have step : (sideMultigraph O).Step (O.interiorVert i)
        (O.interiorVert (O.interiorAlpha i)) := by
      refine ⟨sideEdgeOf O i, not_false, ?_⟩
      exact sideMultigraph_ends O i
    rw [first, second] at step
    exact (Relation.ReflTransGen.single step).trans ih

/-- Original cubicity, short-cycle exclusion and cyclic-five connectivity
supply the connected exterior required by the strict replacement theorem. -/
theorem connected_of_original_geometry (regular : (graph O).IsRegularOfDegree 3)
    (triangles : TriangleFree (G := graph O))
    (squares : FourCycleFree (G := graph O))
    (cyclic : CyclicallyFiveEdgeConnected (graph O)) :
    (sideMultigraph O).Connected := by
  intro u v
  exact sideReach_of_exterior_reachable O
    ((exteriorGraph_connected O regular triangles squares cyclic).preconnected u v)

/-- The original endpoint-simple cubic rotation supplies the actual degree
of its primal simple graph through the existing faithful dart equivalence. -/
theorem original_regular (simple : Function.Injective (expanded O).endpoints)
    (cubic : (expanded O).IsCubic) : (graph O).IsRegularOfDegree 3 := by
  let data := GoertzelV24RotationSystemPrimalGraphBacking.graphData (expanded O) simple
  have backed : data.toRotationSystem.IsCubic :=
    RotationSystemExactTransport.cubic (expanded O) data.toRotationSystem
      (GoertzelV24RotationSystemPrimalGraphBacking.primalDartEquiv (expanded O) simple)
      (Equiv.refl (V ⊕ Fin 8)) (fun _ => rfl) cubic
  have regular := data.toRotationSystem_isCubic_iff.mp backed
  intro v
  exact (degree_instance_independent v _ _).trans (regular v)

/-- The literal expanded patch has eight distinct core vertices. Existing
normal-form geometry consequently derives both girth restrictions from the
original cyclic-five graph, without any smaller-map facial hypothesis. -/
theorem connected (simple : Function.Injective (expanded O).endpoints)
    (cubic : (expanded O).IsCubic)
    (cyclic : CyclicallyFiveEdgeConnected (graph O)) :
    (sideMultigraph O).Connected := by
  let data := GoertzelV24RotationSystemPrimalGraphBacking.graphData (expanded O) simple
  have regular := original_regular O simple cubic
  obtain ⟨triangles, squares⟩ := girth_of_cyclicallyFive data regular cyclic
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  exact connected_of_original_geometry O regular triangles squares cyclic

/-- The original expanded map now supplies the previously explicit exterior
guard of the literal four-vertex strict reduction. Colouring selection is
still a separate obligation. -/
theorem smaller_geometry (simple : Function.Injective (expanded O).endpoints)
    (sphere : BridgelessSphericalCubicMapData (expanded O))
    (cyclic : CyclicallyFiveEdgeConnected (graph O)) :
    (sideMultigraph O).Connected ∧
      BridgelessSphericalCubicMapData
        (O.composeRotationSystem tree (Equiv.refl (Fin 6))) ∧
      Fintype.card (V ⊕ Fin 4) < Fintype.card (V ⊕ Fin 8) := by
  have outside := connected O simple sphere.spherical.cubic cyclic
  exact ⟨outside, FullereneL0Geometry.smaller_geometry O (Equiv.refl _) outside sphere⟩

end
end Mettapedia.GraphTheory.FourColor.L0ExteriorConnectivity
