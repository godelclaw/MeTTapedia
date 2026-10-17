import Mettapedia.GraphTheory.FourColor.PortTangleKempeRestriction
import Mettapedia.GraphTheory.FourColor.GoertzelV24VertexSidePrimalKempeTrail

/-! # A boundary-free shore component is one complete source component

The same original edge identities and complete colouring are retained.
Absence of selected ports prevents the source component from crossing the
cut. No bound on the shore, its component or the deleted region is used.
-/
namespace Mettapedia.GraphTheory.FourColor.RotationShoreKempeLift

open _root_.SimpleGraph
open GoertzelV24RotationCutDartDecomposition
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24HexagonPairingTargetAwareBoundary
open PortTangleKempeRestriction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (RS : RotationSystem V E) (keep : V → Prop) (outer : RetainedDart RS keep)

abbrev T := ofOpenTangleData (ofVertexSide RS keep outer)
abbrev D := InternalDart RS keep ⊕ BoundaryDart RS keep
def ambient (d : D RS keep) : RS.D :=
  ((retainedDartEquivInternalSumBoundary RS keep).symm d).val
def edge (d : D RS keep) : E := RS.edgeOf (ambient RS keep d)
def retained (d : RS.D) (h : keep (RS.vertOf d)) : D RS keep :=
  retainedDartEquivInternalSumBoundary RS keep ⟨d,h⟩

theorem ambient_retained (d : RS.D) (h : keep (RS.vertOf d)) :
    ambient RS keep (retained RS keep d h) = d :=
  congrArg Subtype.val ((retainedDartEquivInternalSumBoundary RS keep).symm_apply_apply _)

theorem ambient_injective : Function.Injective (ambient RS keep) := by
  intro d e same
  exact (retainedDartEquivInternalSumBoundary RS keep).symm.injective (Subtype.ext same)

theorem vertex (d : D RS keep) : ((T RS keep outer).vert d).val = RS.vertOf (ambient RS keep d) := by
  cases d <;> rfl

theorem edge_alpha (i : InternalDart RS keep) :
    edge RS keep (.inl ((T RS keep outer).alpha i)) = edge RS keep (.inl i) :=
  RS.edge_alpha i.val.val

def view (C : RS.EdgeColoring Color) : Coloring (T RS keep outer) where
  color d := C (edge RS keep d)
  invariant i := congrArg C (edge_alpha RS keep outer i)

variable (C : RS.EdgeColoring Color) (pair : TaitColorPair)

theorem same_edge_connected (d e : D RS keep)
    (active : pairActiveDart (view RS keep outer C) pair d)
    (same : edge RS keep d = edge RS keep e) :
    KempeConnected (T RS keep outer) (view RS keep outer C) pair d e := by
  have activeE : pairActiveDart (view RS keep outer C) pair e := by
    change pairActiveColor pair (C (edge RS keep e))
    exact same ▸ active
  rcases RS.edge_fiber_two_cases rfl same.symm with equal | reverse
  · exact (ambient_injective RS keep equal) ▸ Relation.EqvGen.refl d
  · have retainedD := ((T RS keep outer).vert d).property
    have retainedE := ((T RS keep outer).vert e).property
    rw [vertex] at retainedD retainedE
    let i : InternalDart RS keep := ⟨⟨ambient RS keep d,retainedD⟩,reverse ▸ retainedE⟩
    have first : d = .inl i := ambient_injective RS keep rfl
    have second : e = .inl ((T RS keep outer).alpha i) := ambient_injective RS keep reverse
    exact Relation.EqvGen.rel _ _ ⟨active,activeE,Or.inr ⟨i,first,second⟩⟩

variable (K : (C.bicoloredSubgraph pair.colors.1 pair.colors.2).ConnectedComponent)

/-- Restricting one source component gives a saturated shore region,
possibly with several shore components. -/
theorem source_region : KempeRegion (T RS keep outer) (view RS keep outer C) pair
    (fun d => edge RS keep d ∈ C.kempeComponentSet pair.colors.1 pair.colors.2 K) where
  active d h := C.mem_bicoloredSet_of_mem_kempeComponentSet h
  alpha_closed i := by rw [edge_alpha]
  vertex_closed d e activeD activeE sameVertex := by
    by_cases same : edge RS keep d = edge RS keep e
    · rw [same]
    have adjacent : RS.edgeAdjacencyGraph.Adj (edge RS keep d) (edge RS keep e) := by
      refine ⟨same,RS.vertOf (ambient RS keep d),?_,?_⟩
      · exact RS.mem_endpoints_iff.mpr ⟨_,RS.mem_dartsOn.mpr rfl,rfl⟩
      · refine RS.mem_endpoints_iff.mpr ⟨ambient RS keep e,RS.mem_dartsOn.mpr rfl,?_⟩
        rw [← vertex RS keep outer d,← vertex RS keep outer e,sameVertex]
    exact ⟨fun h => C.mem_kempeComponentSet_of_adj h adjacent activeE,
      fun h => C.mem_kempeComponentSet_of_adj h adjacent.symm activeD⟩

omit K in
theorem connected_maps_to_source (root : D RS keep)
    (active : pairActiveDart (view RS keep outer C) pair root) (d : D RS keep)
    (connected : KempeConnected (T RS keep outer) (view RS keep outer C) pair root d) :
    edge RS keep d ∈ C.kempeComponentSet pair.colors.1 pair.colors.2
      ((C.bicoloredSubgraph pair.colors.1 pair.colors.2).connectedComponentMk ⟨edge RS keep root,active⟩) :=
  (selected_iff_of_connected (source_region RS keep outer C pair _) connected).mp
    (C.mem_kempeComponentSet_self active)

omit K in
theorem closed_component (root : D RS keep)
    (active : pairActiveDart (view RS keep outer C) pair root)
    (noPort : ∀ p, ¬ KempeConnected (T RS keep outer) (view RS keep outer C) pair root (.inr p)) :
    let K := (C.bicoloredSubgraph pair.colors.1 pair.colors.2).connectedComponentMk ⟨edge RS keep root,active⟩
    (∀ e, e ∈ C.kempeComponentSet pair.colors.1 pair.colors.2 K ↔
      ∃ d, KempeConnected (T RS keep outer) (view RS keep outer C) pair root d ∧ edge RS keep d = e) ∧
    (∀ d, edge RS keep d ∈ C.kempeComponentSet pair.colors.1 pair.colors.2 K ↔
      KempeConnected (T RS keep outer) (view RS keep outer C) pair root d) ∧
    (∀ e, e ∈ C.kempeComponentSet pair.colors.1 pair.colors.2 K →
      ∀ v ∈ RS.endpoints e, keep v) := by
  let S (e : E) := ∃ d, KempeConnected (T RS keep outer) (view RS keep outer C) pair root d ∧ edge RS keep d = e
  have endpointsKept (e : E) (he : S e) : ∀ v ∈ RS.endpoints e, keep v := by
    obtain ⟨d,connected,rfl⟩ := he
    cases d with
    | inr p => exact (noPort p connected).elim
    | inl i =>
      intro v hv
      change v ∈ RS.endpoints (RS.edgeOf i.val.val) at hv
      rw [RS.endpoints_eq_pair_of_mem (RS.mem_dartsOn.mpr rfl)] at hv
      rcases Finset.mem_insert.mp hv with same | same
      · exact same ▸ i.val.property
      · exact (Finset.mem_singleton.mp same) ▸ i.property
  have saturated {e f : E} (he : S e) (adjacent : RS.edgeAdjacencyGraph.Adj e f)
      (activeF : f ∈ C.bicoloredSet pair.colors.1 pair.colors.2) : S f := by
    obtain ⟨ne,v,ve,vf⟩ := adjacent
    obtain ⟨de,hde,hvde⟩ := RS.mem_endpoints_iff.mp ve
    obtain ⟨df,hdf,hvdf⟩ := RS.mem_endpoints_iff.mp vf
    have kept := endpointsKept e he v ve
    let x := retained RS keep de (hvde ▸ kept)
    let y := retained RS keep df (hvdf ▸ kept)
    have ex : edge RS keep x = e := by rw [edge,ambient_retained];exact RS.mem_dartsOn.mp hde
    have ey : edge RS keep y = f := by rw [edge,ambient_retained];exact RS.mem_dartsOn.mp hdf
    obtain ⟨d,joined,ed⟩ := he
    have activeD := pairActiveDart_of_kempeConnected _ _ pair active joined
    have dx := same_edge_connected RS keep outer C pair d x activeD (ed.trans ex.symm)
    have activeX := pairActiveDart_of_kempeConnected _ _ pair active (Relation.EqvGen.trans _ _ _ joined dx)
    have activeY : pairActiveDart (view RS keep outer C) pair y := by
      change C (edge RS keep y) = _ ∨ C (edge RS keep y) = _
      rw [ey]
      exact activeF
    have atVertex : (T RS keep outer).vert x = (T RS keep outer).vert y := by
      apply Subtype.ext
      rw [vertex,vertex,ambient_retained,ambient_retained,hvde,hvdf]
    exact ⟨y,Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ joined dx)
      (Relation.EqvGen.rel _ _ ⟨activeX,activeY,Or.inl atVertex⟩),ey⟩
  let K := (C.bicoloredSubgraph pair.colors.1 pair.colors.2).connectedComponentMk ⟨edge RS keep root,active⟩
  have sourceSubset (e) (he : e ∈ C.kempeComponentSet pair.colors.1 pair.colors.2 K) : S e := by
    obtain ⟨ha,hk⟩ := he
    obtain ⟨walk⟩ := SimpleGraph.ConnectedComponent.exact hk.symm
    have carry {a b : C.bicoloredSet pair.colors.1 pair.colors.2}
        (w : (C.bicoloredSubgraph pair.colors.1 pair.colors.2).Walk a b) : S a.val → S b.val := by
      induction w with
      | nil => exact id
      | @cons a b z edge w ih => exact fun h => ih (saturated h edge b.property)
    exact carry walk ⟨root,Relation.EqvGen.refl _,rfl⟩
  have image (e) : e ∈ C.kempeComponentSet pair.colors.1 pair.colors.2 K ↔ S e := by
    constructor
    · exact sourceSubset e
    · rintro ⟨d,joined,rfl⟩
      exact connected_maps_to_source RS keep outer C pair root active d joined
  refine ⟨image,?_,fun e h => endpointsKept e ((image e).mp h)⟩
  intro d
  constructor
  · intro h
    obtain ⟨x,joined,same⟩ := (image _).mp h
    have ax := pairActiveDart_of_kempeConnected _ _ pair active joined
    exact Relation.EqvGen.trans _ _ _ joined (same_edge_connected RS keep outer C pair x d ax same)
  · exact connected_maps_to_source RS keep outer C pair root active d

private theorem swap_eq (pair : TaitColorPair) (x : Color) :
    Color.swap pair.colors.1 pair.colors.2 x = Equiv.swap pair.colors.1 pair.colors.2 x := by
  cases pair <;> revert x <;> decide +kernel

attribute [local instance] Classical.propDecidable

omit K in
/-- The whole source switch restricts to exactly the original physical
component switch. Every source edge touching the deleted side stays fixed. -/
theorem switch_commutes (root : D RS keep)
    (active : pairActiveDart (view RS keep outer C) pair root)
    (noPort : ∀ p, ¬ KempeConnected (T RS keep outer) (view RS keep outer C) pair root (.inr p)) :
    let K := (C.bicoloredSubgraph pair.colors.1 pair.colors.2).connectedComponentMk ⟨edge RS keep root,active⟩
    view RS keep outer (C.swapOnKempeComponent pair.colors.1 pair.colors.2 K) =
      switchRegion _ (view RS keep outer C) pair
        (fun d => KempeConnected (T RS keep outer) (view RS keep outer C) pair root d)
        (component_kempeRegion _ _ pair root active) ∧
    ∀ e v, v ∈ RS.endpoints e → ¬ keep v →
      C.swapOnKempeComponent pair.colors.1 pair.colors.2 K e = C e := by
  classical
  obtain ⟨image,members,kept⟩ := closed_component RS keep outer C pair root active noPort
  constructor
  · apply Coloring.ext'
    funext d
    change (C.swapOnKempeComponent pair.colors.1 pair.colors.2 _ (edge RS keep d)) = _
    by_cases selected : KempeConnected (T RS keep outer) (view RS keep outer C) pair root d
    · rw [C.swapOnKempeComponent_apply_of_mem ((members d).mpr selected)]
      exact (swap_eq pair (C (edge RS keep d))).symm.trans
        (switchRegion_color_of_mem (T RS keep outer) (view RS keep outer C) pair _
          (component_kempeRegion _ _ pair root active) selected).symm
    · rw [C.swapOnKempeComponent_apply_of_not_mem (fun h => selected ((members d).mp h))]
      exact (switchRegion_color_of_not_mem (T RS keep outer) (view RS keep outer C) pair _
        (component_kempeRegion _ _ pair root active) selected).symm
  · intro e v hv outside
    exact C.swapOnKempeComponent_apply_of_not_mem (fun h => outside (kept e h v hv))

end
end Mettapedia.GraphTheory.FourColor.RotationShoreKempeLift
