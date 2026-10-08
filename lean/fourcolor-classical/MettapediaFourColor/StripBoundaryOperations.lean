import MettapediaFourColor.StripBoundaryCollar
import MettapediaFourColor.StripSpineActual

/-!
# Current boundary components and joint strip recolouring

The ordered collar constrains connections in every current exterior
colouring. Every shared Boolean choice on its whole current components
has a physical history, coordinated with a compatible five-vertex witness
on the actual three-hole induced map. The same endpoint supplies the exact
punctured-source relation. The three omitted vertices are still open.
-/

namespace FourColor.StripBoundaryOperations

open SimpleGraph Color TriangleStripAnchors StripHighPortExample
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

abbrev outer := StripSpineActual.outer ambient sourceHom
abbrev active := StripSpineActual.active ambient sourceHom
abbrev partialMap := StripSpineActual.partialMap ambient sourceHom

theorem outer_eq : ∀ v : Fin 39, v ∈ outer ↔ v.val < 31 := by decide +kernel
theorem active_eq : ∀ v : Fin 39, v ∈ active ↔ v ≠ 31 ∧ v ≠ 33 ∧ v ≠ 36 :=
  by decide +kernel

def exteriorEmbed : exterior →g ambient where
  toFun := includeExterior
  map_rel' := fun edge => (exterior_adj _ _).mp edge

def exteriorRetract : StripSpinePreparation.restricted ambient outer →g exterior where
  toFun v := if h : v.val < 31 then ⟨v.val,h⟩ else 0
  map_rel' := by
    intro u v edge
    have hu := (outer_eq u).mp edge.1
    have hv := (outer_eq v).mp edge.2.1
    change exterior.Adj (if h : u.val < 31 then ⟨u.val,h⟩ else 0)
      (if h : v.val < 31 then ⟨v.val,h⟩ else 0)
    simp only [dite_eq_left hu,dite_eq_left hv]
    exact (exterior_adj _ _).mpr edge.2.2

def realization : StripSpineActual.ExteriorRealization ambient sourceHom exterior where
  embed := exteriorEmbed
  include_mem := fun v => (outer_eq _).mpr v.isLt
  retract := exteriorRetract
  retract_include := by
    intro v
    change (if h : v.val < 31 then ⟨v.val,h⟩ else 0) = v
    simp
  include_retract := by
    intro v hv
    have bound := (outer_eq v).mp hv
    change includeExterior (if h : v.val < 31 then ⟨v.val,h⟩ else 0) = v
    rw [dite_eq_left bound]
    exact Fin.ext rfl

theorem source_live : ∀ v : Fin 19, StripPartialColouring.Live StripPartialColouring.holes v →
    sourceHom v ∈ active := by
  intro v
  refine Fin.addCases (m := 11) (n := 8)
    (motive := fun v => StripPartialColouring.Live StripPartialColouring.holes v →
      sourceHom v ∈ active) ?_ ?_ v
  · intro i _
    exact (by decide +kernel : ∀ i : Fin 11,
      sourceHom (StripResponseSummary.port i) ∈ active) i
  · intro i live
    exact (by decide +kernel : ∀ i : Fin 8, i ∉ StripPartialColouring.holes →
      sourceHom (TriangleStripAnchors.vertex0099 i) ∈ active) i
        ((StripPartialColouring.live_core _ i).mp live)

def sourceReading : (input0099.graph.induce
    {v | StripPartialColouring.Live StripPartialColouring.holes v}) →g partialMap where
  toFun v := ⟨sourceHom v,source_live v v.property⟩
  map_rel' := fun edge => sourceHom.map_rel edge

theorem aligned (i : Fin 11) :
    sourceReading ⟨StripResponseSummary.port i,StripPartialColouring.live_port _ i⟩ =
      realization.observe (StripHighPortExample.port i) := by
  apply Subtype.ext
  exact StripSixPhaseExample.boundary_aligned i

/-- The geometric alternative is independently supplied for every
current colouring. At least one alternating complementary connection
is absent; it is not a favourable connection assumption. -/
theorem connection_alternative (C : exterior.Coloring Color) (a b c d : Color)
    (apart : ∀ e, (e = a ∨ e = b) → (e = c ∨ e = d) → False)
    (u x v y : Fin 11) (ux : u < x) (xv : x < v) (vy : v < y)
    (activeU : C (port u) = a ∨ C (port u) = b)
    (activeX : C (port x) = c ∨ C (port x) = d) :
    let K := (C.bicoloredSubgraph a b).connectedComponentMk ⟨port u,activeU⟩
    let L := (C.bicoloredSubgraph c d).connectedComponentMk ⟨port x,activeX⟩
    port v ∉ C.kempeComponentSet a b K ∨ port y ∉ C.kempeComponentSet c d L :=
  StripBoundaryCollar.collar.connection_alternative StripBoundaryCollar.cyclic
    StripBoundaryCollar.connected StripBoundaryCollar.planar C a b c d apart
      u x v y ux xv vy activeU activeX

/-- Every observed port of one actual component shares the same decision. -/
theorem shared_port (C : exterior.Coloring Color) (a b : Color)
    (bits : (C.bicoloredSubgraph a b).ConnectedComponent → Bool)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent) (i : Fin 11)
    (hi : port i ∈ C.kempeComponentSet a b K) :
    SimpleGraph.KempeComponentChoices.choose C a b bits (port i) =
      if bits K then Equiv.swap a b (C (port i)) else C (port i) :=
  SimpleGraph.KempeComponentChoices.component_readback C a b bits K hi

/-- Arbitrary inputs and arbitrary shared component choices have a
genuine coordinated history and one common retained source witness. -/
theorem joint_phase (C : exterior.Coloring Color) (a b : Color)
    (bits : (C.bicoloredSubgraph a b).ConnectedComponent → Bool) :
    ∃ old target : partialMap.Coloring Color,
      old.comp realization.observe = C ∧
      target.comp realization.observe = SimpleGraph.KempeComponentChoices.choose C a b bits ∧
      Nonempty (History old target) ∧
      StripSourceExtension.ProperBoundary
        (fun i => SimpleGraph.KempeComponentChoices.choose C a b bits (port i)) ∧
      ∃ x y, StripPuncturedExtension.r5 StripPartialColouring.holes
        (fun i => SimpleGraph.KempeComponentChoices.choose C a b bits (port i)) x y := by
  obtain ⟨old,target,first,last,history⟩ := StripSpineActual.supplied_phase realization
    source_injective source_covers C a b bits
  refine ⟨old,target,first,last,history,?_⟩
  have witness := StripJointPrefixTransport.source_witness StripPartialColouring.holes
    sourceReading realization.observe port aligned target
  change StripSourceExtension.ProperBoundary
      (fun i => (target.comp realization.observe) (port i)) ∧
    (∃ x y, StripPuncturedExtension.r5 StripPartialColouring.holes
      (fun i => (target.comp realization.observe) (port i)) x y) at witness
  rw [last] at witness
  exact witness

end FourColor.StripBoundaryOperations
