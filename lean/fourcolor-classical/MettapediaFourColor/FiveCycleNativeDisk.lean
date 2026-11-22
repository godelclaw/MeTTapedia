import MettapediaFourColor.InducedFiveCycleShores
import MettapediaFourColor.NativeFiveSideBoundary
import MettapediaFourColor.NativeFaceSideShore
import MettapediaFourColor.NativeSimpleRealization
import MettapediaFourColor.SphericalTriangleCuts
import MettapediaFourColor.NativeShoreDartBudget

/-!
# An induced pentagon supplies an actual smaller native disk

The source face cut constructs the complete retained dart system. Its
graph is exactly the induced vertex shore, including every source edge.
Connectedness, a simple five-sided boundary, triangular inner faces and
the disk Euler identity are derived from the original sphere. Every
interior degree is unchanged, and a proper shore omits actual source
darts. No colouring or recursive cap admission is assumed.
-/
namespace FourColor.FiveCycleNativeDisk

open SimpleGraph Equiv Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (C : cycleGraph 5 ↪g G)

local notation "R" => rotation.toRotationSystem
local notation "p" => InducedFiveCycleShores.walk C
local notation "boundary" => InducedFiveCycleShores.vertices C

def cut : Finset G.edgeSet := NativeSphericalCycleCut.support p

theorem cut_five : (cut C).card = 5 :=
  NativeSphericalCycleCut.support_card p (InducedFiveCycleShores.walk_cycle C).isTrail

theorem cut_member (d : G.Dart) : (R).edgeOf d ∈ cut C ↔ d.edge ∈ (p).edges := by
  simp only [cut,NativeSphericalCycleCut.support,Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

theorem endpoints (d : G.Dart) (member : (R).edgeOf d ∈ cut C) : d.fst ∈ boundary := by
  rw [← InducedFiveCycleShores.rim]
  exact List.mem_toFinset.mpr
    ((p).fst_mem_support_of_mem_edges ((cut_member rotation C d).mp member))

private theorem step : ∀ i : Fin 5, (cycleGraph 5).Adj i (i + 1) := by decide +kernel

omit [Fintype V] [DecidableEq V] in
theorem boundary_edge_support (i j : Fin 5) (edge : (cycleGraph 5).Adj i j) :
    s(C i,C j) ∈ (p).edges := by
  fin_cases i <;> fin_cases j
  all_goals first
    | exact False.elim ((by decide : ¬ (cycleGraph 5).Adj _ _) edge)
    | change _ ∈ [s(C 0,C 1),s(C 1,C 2),s(C 2,C 3),s(C 3,C 4),s(C 4,C 0)]
      simp [Sym2.eq_swap]

theorem boundary_incident (v : V) (member : v ∈ boundary) :
    ∃ d : G.Dart, d.fst = v ∧ (R).edgeOf d ∈ cut C := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp member
  let d : G.Dart := ⟨(C i,C (i+1)),C.map_adj_iff.mpr (step i)⟩
  exact ⟨d,rfl,(cut_member rotation C d).mpr (boundary_edge_support C i (i+1) (step i))⟩

theorem boundary_edges (u : V) (hu : u ∈ boundary) (v : V) (hv : v ∈ boundary)
    (edge : (rotationPrimalGraph (R)).Adj u v) :
    ∃ d : G.Dart, d.fst = u ∧ d.snd = v ∧ (R).edgeOf d ∈ cut C := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
  have adjacent : G.Adj (C i) (C j) := by
    simpa only [EulerianSimpleColouring.primal] using edge
  let d : G.Dart := ⟨(C i,C j),adjacent⟩
  exact ⟨d,rfl,rfl,(cut_member rotation C d).mpr
    (boundary_edge_support C i j (C.map_adj_iff.mp adjacent))⟩

variable (side : OrbitFace rotation.toRotationSystem → Prop)
  (separates : NativeFaceSideRotation.Cut rotation.toRotationSystem side (cut C))

local notation "left" => CycleFaceShores.left rotation p side

include rotation C side separates in
theorem graph_cut (d : G.Dart) : d.edge ∈ (p).edges ↔
    (side (dartOrbitFace (R) d) ∧ ¬ side (dartOrbitFace (R) d.symm)) ∨
    (side (dartOrbitFace (R) d.symm) ∧ ¬ side (dartOrbitFace (R) d)) :=
  (cut_member rotation C d).symm.trans (separates d)

include rotation C side in
theorem shore_value : NativeFaceShores.left (R) boundary side = left := by
  ext v
  simp only [NativeFaceShores.left,CycleFaceShores.left,InducedFiveCycleShores.rim]
  rfl

include rotation C side separates in
theorem opposite_nonempty : (NativeFaceSideRotation.opposite (R) side).Nonempty := by
  apply Finset.card_pos.mp
  rw [NativeFaceSideRotation.opposite_card (R) side (cut C) separates,cut_five C]
  decide

def root : NativeFaceSideRotation.Dart (R) side :=
  (opposite_nonempty rotation C side separates).choose

include rotation C side separates in
theorem root_outside : ¬ side (dartOrbitFace (R) (root rotation C side separates).val) :=
  (Finset.mem_filter.mp (opposite_nonempty rotation C side separates).choose_spec).2

abbrev raw := NativeFaceSideRotation.rotation (R) side (root rotation C side separates)

/-- The graph equivalence retains every original source vertex literally. -/
def graphIso : rotationPrimalGraph (raw rotation C side separates) ≃g
    G.induce (left : Set V) where
  toEquiv := {
    toFun v := ⟨v.val,by
      have member := NativeFaceSideShore.member (R) boundary side v
      rwa [shore_value rotation C side] at member⟩
    invFun v := ⟨v.val,by
      have member : v.val ∈ NativeFaceShores.left (R) boundary side := by
        rw [shore_value rotation C side]
        exact v.property
      obtain ⟨d,label,kept⟩ := NativeFaceSideShore.incident (R) boundary side (cut C)
        separates (boundary_incident rotation C) v.val member
      exact ⟨d,kept,label⟩⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  map_rel_iff' := by
    intro u v
    change G.Adj u.val v.val ↔ (rotationPrimalGraph (raw rotation C side separates)).Adj u v
    have original := NativeFaceSideShore.adjacency (R) boundary side (cut C)
      separates (EulerianSphere.ofSimple rotation sphere) (endpoints rotation C)
      (boundary_edges rotation C) (root rotation C side separates) u v
    rw [EulerianSimpleColouring.primal] at original
    exact original.symm

include sphere in
theorem graphIso_value (v : NativeFaceSideRotation.Vertex (R) side) :
    (graphIso rotation sphere C side separates v).val = v.val := rfl

include rotation C side sphere separates in
theorem connected : (rotationPrimalGraph (raw rotation C side separates)).Connected :=
  (graphIso rotation sphere C side separates).connected_iff.mpr
    (InducedFiveCycleShores.connected rotation sphere C side
      (graph_cut rotation C side separates)).1

theorem simple : NativeSimpleCore.Simple (raw rotation C side separates) := by
  intro a b source target
  apply Subtype.ext
  apply SimpleGraph.Dart.ext
  exact Prod.ext (congrArg Subtype.val source) (congrArg Subtype.val target)

include rotation in
theorem old_simple : NativeSimpleCore.Simple (R) := by
  intro a b source target
  exact SimpleGraph.Dart.ext _ _ (Prod.ext source target)

include rotation C side sphere separates in
theorem two_neighbours : SphericalTriangulationBounds.TwoNeighbours (G.induce (left : Set V)) := by
  intro v
  by_cases onBoundary : v.val ∈ boundary
  · obtain ⟨i,_,value⟩ := Finset.mem_image.mp onBoundary
    have kept (j : Fin 5) : C j ∈ left := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,Or.inl ?_⟩
      rw [InducedFiveCycleShores.rim]
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    refine ⟨⟨C (i-1),kept _⟩,⟨C (i+1),kept _⟩,?_,?_,?_⟩
    · change G.Adj v.val (C (i-1))
      rw [← value]
      apply C.map_adj_iff.mpr
      fin_cases i <;> decide +kernel
    · change G.Adj v.val (C (i+1))
      rw [← value]
      exact C.map_adj_iff.mpr (step i)
    · intro same
      have indices := C.injective (congrArg Subtype.val same)
      fin_cases i <;> exact (by decide : ¬ ((_ : Fin 5) = _)) indices
  · have absent : v.val ∉ CycleFaceShores.right rotation p side := by
      intro other
      have member := Finset.mem_inter.mpr ⟨v.property,other⟩
      rw [CycleFaceShores.intersection rotation sphere p side
        (graph_cut rotation C side separates),
        InducedFiveCycleShores.rim] at member
      exact onBoundary member
    have kept (w : V) (edge : G.Adj v.val w) : w ∈ left := by
      by_contra missing
      have cover := CycleFaceShores.cover rotation sphere p side
      have other : w ∈ CycleFaceShores.right rotation p side := by
        have member : w ∈ left ∪ CycleFaceShores.right rotation p side :=
          cover.symm ▸ Finset.mem_univ w
        exact (Finset.mem_union.mp member).resolve_left missing
      exact CycleFaceShores.no_cross rotation sphere p side
        (graph_cut rotation C side separates) v.property absent other missing edge
    obtain ⟨a,b,ha,hb,different⟩ := SphericalTriangleCuts.two_neighbours G rotation sphere v.val
    exact ⟨⟨a,kept a ha⟩,⟨b,kept b hb⟩,ha,hb,
      fun same => different (congrArg Subtype.val same)⟩

include rotation C side sphere separates in
theorem minimum : ∀ v, 2 ≤ degree (raw rotation C side separates) v := by
  intro v
  let iso := graphIso rotation sphere C side separates
  let w := iso v
  obtain ⟨a,b,ha,hb,different⟩ := two_neighbours rotation sphere C side separates w
  have many : 1 < ((G.induce (left : Set V)).neighborFinset w).card :=
    Finset.one_lt_card_iff_nontrivial.mpr ⟨a,
      by
        change a ∈ (G.induce (left : Set V)).neighborFinset w
        exact ((G.induce (left : Set V)).mem_neighborFinset w a).mpr ha,b,
      by
        change b ∈ (G.induce (left : Set V)).neighborFinset w
        exact ((G.induce (left : Set V)).mem_neighborFinset w b).mpr hb,different⟩
  rw [SimpleGraph.card_neighborFinset_eq_degree] at many
  have count := iso.degree_eq v
  have native := NativeSimpleRealization.degree (raw rotation C side separates)
    (simple rotation C side separates) v
  change (G.induce (left : Set V)).degree (iso v) =
    (rotationPrimalGraph (raw rotation C side separates)).degree v at count
  change 1 < (G.induce (left : Set V)).degree (iso v) at many
  omega

include rotation C side sphere separates in
theorem disk : TriangularDiskDouble.DiskGeometry (raw rotation C side separates) where
  connected := connected rotation sphere C side separates
  cyclic := EulerianDartDeletion.cyclic (R) (NativeFaceSideRotation.keep (R) side)
    (NativeFaceSideRotation.closed (R) side) (EulerianSphere.ofSimple rotation sphere)
    (root rotation C side separates)
  euler := NativeFaceSidePlanarity.euler (R) side (EulerianSphere.ofSimple rotation sphere)
    (root rotation C side separates) (connected rotation sphere C side separates)
  outer_simple := NativeFiveSideBoundary.outer_simple (R) side (cut C)
    separates (EulerianSphere.ofSimple rotation sphere)
    (old_simple rotation) (cut_five C) (root rotation C side separates)
    (root_outside rotation C side separates)
  triangles := NativeFiveSideBoundary.inner_triangles (R) side (cut C)
    separates (EulerianSphere.ofSimple rotation sphere)
    (old_simple rotation) (cut_five C) (root rotation C side separates)
    (root_outside rotation C side separates)
  minimum := minimum rotation sphere C side separates

include rotation C side sphere separates in
theorem interior_degree (v : NativeFaceSideRotation.Vertex (R) side)
    (away : v.val ∉ boundary) :
    degree (raw rotation C side separates) v = G.degree v.val :=
  (NativeFaceSideShore.degree_unchanged (R) boundary side (cut C) separates
    (EulerianSphere.ofSimple rotation sphere) (endpoints rotation C)
    (root rotation C side separates) v away).trans
      (EulerianSimpleColouring.degree G rotation v.val)

def shoreColouring {Palette : Type*}
    (colour : (rotationPrimalGraph (raw rotation C side separates)).Coloring Palette) :
    (G.induce (left : Set V)).Coloring Palette :=
  .mk (fun v => colour ((graphIso rotation sphere C side separates).symm v))
    (fun edge => colour.valid
      ((graphIso rotation sphere C side separates).symm.map_rel_iff.mpr edge))

include rotation C side sphere separates in
theorem strict_darts (selected : Nonempty {f // side f}) (other : Nonempty {f // ¬ side f}) :
    Nat.card (raw rotation C side separates).D < Nat.card G.Dart := by
  have strict := (InducedFiveCycleShores.proper rotation sphere C side
    (graph_cut rotation C side separates) selected other).1
  obtain ⟨v,missing⟩ : ∃ v, v ∉ left := by
    by_contra absent
    push Not at absent
    have all := Finset.eq_univ_of_forall absent
    rw [all,Finset.card_univ] at strict
    exact lt_irrefl _ strict
  obtain ⟨a,b,ha,_hb,_different⟩ := SphericalTriangleCuts.two_neighbours G rotation sphere v
  let d : G.Dart := ⟨(v,a),ha⟩
  simp only [Nat.card_eq_fintype_card]
  apply NativeFaceSideShore.strict_darts (R) boundary side (root rotation C side separates) d
  rwa [shore_value]

include rotation C side sphere separates in
theorem boundary_budget (lower : ℕ) (low : ∀ v, lower ≤ G.degree v)
    (selected : Nonempty {f // side f}) (other : Nonempty {f // ¬ side f}) :
    Nat.card (raw rotation C side separates).D + 2 * lower ≤ Nat.card G.Dart := by
  have strict := (InducedFiveCycleShores.proper rotation sphere C side
    (graph_cut rotation C side separates) selected other).1
  obtain ⟨v,missing⟩ : ∃ v, v ∉ left := by
    by_contra absent
    push Not at absent
    have all := Finset.eq_univ_of_forall absent
    rw [all,Finset.card_univ] at strict
    exact lt_irrefl _ strict
  have loss := NativeShoreDartBudget.omitted_vertex (R) boundary side
    (root rotation C side separates) v (by rwa [shore_value])
  rw [EulerianSimpleColouring.degree] at loss
  have lower := low v
  change Nat.card (raw rotation C side separates).D + 2 * G.degree v ≤
    Nat.card G.Dart at loss
  omega

end
end FourColor.FiveCycleNativeDisk
