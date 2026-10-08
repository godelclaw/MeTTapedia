import MettapediaFourColor.StripSpinePreparation
import MettapediaFourColor.StripJointPrefixTransport
import Mettapedia.GraphTheory.Kempe.ComponentChoices

/-!
# Shared exterior choices with an actual retained strip witness

An exterior realization identifies its vertices with the complement of the
eight source vertices. The three-hole map is the actual induced graph, so
isolated bookkeeping vertices are absent. Every exterior colouring has a
joint five-vertex witness. Every physical exterior history lifts to any
compatible joint endpoint. Whole-component Boolean choices are one consumer.

This statement does not yet select a choice that restores the three holes.
-/

namespace FourColor.StripSpineActual

open SimpleGraph Color TriangleStripAnchors
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

variable {V W : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V)
  (read : input0099.graph →g G) (H : SimpleGraph W)

abbrev outer := StripSpinePreparation.exterior G read
abbrev active := outer G read ∪ StripSpinePreparation.restored G read
abbrev partialMap := G.induce (active G read : Set V)

/-- Both directions retain the same ambient vertices. No boundary
colouring or compatible internal witness is a field of the realization. -/
structure ExteriorRealization where
  embed : H →g G
  include_mem : ∀ w, embed w ∈ outer G read
  retract : StripSpinePreparation.restricted G (outer G read) →g H
  retract_include : ∀ w, retract (embed w) = w
  include_retract : ∀ v ∈ outer G read, embed (retract v) = v

variable {G read H}

def ExteriorRealization.observe (e : ExteriorRealization G read H) :
    H →g partialMap G read where
  toFun w := ⟨e.embed w, Finset.mem_union_left _ (e.include_mem w)⟩
  map_rel' := e.embed.map_rel

def actualReading : partialMap G read →g
    StripSpinePreparation.restricted G (active G read) where
  toFun v := v.val
  map_rel' := fun {u v} edge => ⟨u.property,v.property,edge⟩

def ghost (C : (partialMap G read).Coloring Color) :
    (StripSpinePreparation.restricted G (active G read)).Coloring Color :=
  .mk (fun v => if h : v ∈ active G read then C ⟨v,h⟩ else c0) (by
    intro u v edge
    simp only [dite_eq_left edge.1,dite_eq_left edge.2.1]
    exact C.valid edge.2.2)

theorem ghost_inside (C : (partialMap G read).Coloring Color)
    (v : V) (hv : v ∈ active G read) : ghost C v = C ⟨v,hv⟩ := by
  change (if h : v ∈ active G read then C ⟨v,h⟩ else c0) = _
  simp only [dite_eq_left hv]

theorem ghost_actual (C : (partialMap G read).Coloring Color) :
    (ghost C).comp actualReading = C := by
  apply DFunLike.ext
  intro v
  exact ghost_inside C v v.property

variable (e : ExteriorRealization G read H)
  (injective : Function.Injective read)
  (covers : ∀ i ∈ StripSpinePreparation.core, ∀ v, G.Adj (read i) v →
    ∃ j, input0099.graph.Adj i j ∧ read j = v)

include injective covers in
/-- The five retained source colours are supplied for every exterior input. -/
theorem initial (C : H.Coloring Color) :
    ∃ old : (partialMap G read).Coloring Color, old.comp e.observe = C := by
  classical
  obtain ⟨old,agree⟩ := StripSpinePreparation.initial G read injective covers
    (C.comp e.retract)
  refine ⟨old.comp actualReading,?_⟩
  apply DFunLike.ext
  intro w
  exact (agree (e.embed w) (e.include_mem w)).trans
    (congrArg C (e.retract_include w))

include injective covers in
/-- Lifting reaches the whole compatible endpoint on the actual induced
three-hole map. It can require additional switches of the retained vertices. -/
theorem lift_actual {C D : H.Coloring Color} (history : History C D)
    (old target : (partialMap G read).Coloring Color)
    (hold : old.comp e.observe = C) (htarget : target.comp e.observe = D) :
    Nonempty (History old target) := by
  classical
  obtain ⟨smaller⟩ := StripJointPrefixTransport.project_history e.retract history
  have agreement (K : (partialMap G read).Coloring Color) (E : H.Coloring Color)
      (hK : K.comp e.observe = E) :
      ∀ v ∈ outer G read, ghost K v = E.comp e.retract v := by
    intro v hv
    have same := e.include_retract v hv
    have value := DFunLike.congr_fun hK (e.retract v)
    rw [ghost_inside K v (Finset.mem_union_left _ hv)]
    change K ⟨v,_⟩ = E (e.retract v)
    have node : (⟨v,Finset.mem_union_left _ hv⟩ : (active G read : Set V)) =
        e.observe (e.retract v) := Subtype.ext same.symm
    rw [node]
    exact value
  obtain ⟨final,⟨joint⟩,agree⟩ := StripSpinePreparation.lift G read injective covers
    smaller (ghost old) (ghost target) (agreement old C hold) (agreement target D htarget)
  have last : final.comp actualReading = target := by
    apply DFunLike.ext
    intro v
    exact (agree v v.property).trans (ghost_inside target v v.property)
  obtain ⟨actual⟩ := StripJointPrefixTransport.project_history actualReading joint
  rw [ghost_actual,last] at actual
  exact ⟨actual⟩

variable [Finite W]

include injective covers in
/-- A shared choice on whole current exterior components has a physical
joint realization, from every compatible initial five-vertex witness. -/
theorem component_phase (C : H.Coloring Color) (a b : Color)
    (bits : (C.bicoloredSubgraph a b).ConnectedComponent → Bool)
    (old : (partialMap G read).Coloring Color) (hold : old.comp e.observe = C) :
    ∃ target : (partialMap G read).Coloring Color,
      target.comp e.observe = SimpleGraph.KempeComponentChoices.choose C a b bits ∧
      Nonempty (History old target) := by
  let _ := Fintype.ofFinite W
  obtain ⟨target,agree⟩ := initial e injective covers
    (SimpleGraph.KempeComponentChoices.choose C a b bits)
  obtain ⟨history⟩ := SimpleGraph.KempeComponentChoices.physical C a b bits
  exact ⟨target,agree,lift_actual e injective covers history old target hold agree⟩

include injective covers in
/-- No initial or endpoint internal colouring is assumed. Both are
supplied, and the shared exterior phase is coordinated between them. -/
theorem supplied_phase (C : H.Coloring Color) (a b : Color)
    (bits : (C.bicoloredSubgraph a b).ConnectedComponent → Bool) :
    ∃ old target : (partialMap G read).Coloring Color,
      old.comp e.observe = C ∧
      target.comp e.observe = SimpleGraph.KempeComponentChoices.choose C a b bits ∧
      Nonempty (History old target) := by
  obtain ⟨old,agree⟩ := initial e injective covers C
  obtain ⟨target,last,history⟩ := component_phase e injective covers C a b bits old agree
  exact ⟨old,target,agree,last,history⟩

end FourColor.StripSpineActual
