import MettapediaFourColor.StripSpinePreparation
import MettapediaFourColor.StripJointPrefixTransport
import MettapediaFourColor.StripSixPhaseExample
import MettapediaFourColor.StripCapEdgeExample

/-!
# Physical three-hole preparation on the triangulated sphere

Every exterior colouring supplies a genuine colouring of the 36-vertex
partial map. Every physical exterior history lifts to any compatible
partial-map endpoint. Isolated bookkeeping vertices disappear in the
actual induced-graph history; the three holes remain uncoloured.
-/

namespace FourColor.StripSpinePreparationExample

open SimpleGraph Color StripSixPhaseExample
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

abbrev outer := StripSpinePreparation.exterior ambient sourceHom
abbrev hidden := StripSpinePreparation.restored ambient sourceHom
abbrev active := outer ∪ hidden
def partialMap := ambient.induce (active : Set (Fin 39))

theorem outer_eq : ∀ v : Fin 39, v ∈ outer ↔ v.val < 31 := by decide +kernel
theorem active_eq : ∀ v : Fin 39, v ∈ active ↔ v ≠ 31 ∧ v ≠ 33 ∧ v ≠ 36 :=
  by decide +kernel
theorem source_covers : ∀ i ∈ StripSpinePreparation.core, ∀ v, ambient.Adj (sourceHom i) v →
    ∃ j, TriangleStripAnchors.input0099.graph.Adj i j ∧ sourceHom j = v := by
  decide +kernel

def retract : StripSpinePreparation.restricted ambient outer →g exterior where
  toFun v := if h : v.val < 31 then ⟨v.val,h⟩ else 0
  map_rel' := by
    intro u v edge
    have hu := (outer_eq u).mp edge.1
    have hv := (outer_eq v).mp edge.2.1
    change exterior.Adj (if h : u.val < 31 then ⟨u.val,h⟩ else 0)
      (if h : v.val < 31 then ⟨v.val,h⟩ else 0)
    simp only [dite_eq_left hu,dite_eq_left hv]
    exact (exterior_adj _ _).mpr edge.2.2

theorem outside_active (v : Fin 31) : includeExterior v ∈ active := by
  exact Finset.mem_union_left _ ((outer_eq _).mpr v.isLt)

def observe : exterior →g partialMap where
  toFun v := ⟨includeExterior v,outside_active v⟩
  map_rel' := fun edge => (exterior_adj _ _).mp edge

def actualReading : partialMap →g StripSpinePreparation.restricted ambient active where
  toFun v := v.val
  map_rel' := fun {u v} edge => ⟨u.property,v.property,edge⟩

def ghost (C : partialMap.Coloring Color) : (StripSpinePreparation.restricted ambient active).Coloring Color :=
  .mk (fun v => if h : v ∈ active then C ⟨v,h⟩ else c0) (by
    intro u v edge
    simp only [dite_eq_left edge.1,dite_eq_left edge.2.1]
    exact C.valid edge.2.2)

theorem ghost_inside (C : partialMap.Coloring Color) (v : Fin 39) (hv : v ∈ active) :
    ghost C v = C ⟨v,hv⟩ := by
  change (if h : v ∈ active then C ⟨v,h⟩ else c0) = _
  simp only [dite_eq_left hv]

theorem ghost_actual (C : partialMap.Coloring Color) :
    (ghost C).comp actualReading = C := by
  apply DFunLike.ext
  intro v
  exact ghost_inside C v v.property

/-- No hidden colouring is assumed: the arbitrary exterior input is
extended by the structural degree-three law. -/
theorem initial (C : exterior.Coloring Color) :
    ∃ old : partialMap.Coloring Color, old.comp observe = C := by
  obtain ⟨old,agree⟩ := StripSpinePreparation.initial ambient sourceHom source_injective source_covers
    (C.comp retract)
  refine ⟨old.comp actualReading,?_⟩
  apply DFunLike.ext
  intro v
  have same := agree (includeExterior v) ((outer_eq _).mpr v.isLt)
  change old (includeExterior v) = C v
  exact same.trans (by change C (if h : v.val < 31 then ⟨v.val,h⟩ else 0) = C v; simp)

/-- An exterior route can always be coordinated with the five retained
core colours, reaching the actual prescribed partial-map witness. -/
theorem lift_actual {C D : exterior.Coloring Color} (history : History C D)
    (old target : partialMap.Coloring Color)
    (hold : old.comp observe = C) (htarget : target.comp observe = D) :
    Nonempty (History old target) := by
  obtain ⟨smaller⟩ := StripJointPrefixTransport.project_history retract history
  have agreement (K : partialMap.Coloring Color) (E : exterior.Coloring Color)
      (hK : K.comp observe = E) :
      ∀ x ∈ outer, ghost K x = E.comp retract x := by
    intro x hx
    have bound := (outer_eq x).mp hx
    let v : Fin 31 := ⟨x.val,bound⟩
    have same : includeExterior v = x := Fin.ext rfl
    have value : K (observe v) = E v := DFunLike.congr_fun hK v
    rw [ghost_inside K x (Finset.mem_union_left _ hx)]
    change K ⟨x,_⟩ = E (if h : x.val < 31 then ⟨x.val,h⟩ else 0)
    rw [dite_eq_left bound]
    change K ⟨x,_⟩ = E v
    have node : (⟨x,Finset.mem_union_left _ hx⟩ : (active : Set (Fin 39))) = observe v :=
      Subtype.ext same.symm
    rw [node]
    exact value
  obtain ⟨final,⟨joint⟩,agree⟩ := StripSpinePreparation.lift ambient sourceHom source_injective source_covers
    smaller (ghost old) (ghost target) (agreement old C hold) (agreement target D htarget)
  have last : final.comp actualReading = target := by
    apply DFunLike.ext
    intro v
    exact (agree v v.property).trans (ghost_inside target v v.property)
  obtain ⟨actual⟩ := StripJointPrefixTransport.project_history actualReading joint
  rw [ghost_actual,last] at actual
  exact ⟨actual⟩

def ambientReading : partialMap →g ambient where
  toFun v := v.val
  map_rel' := fun edge => edge

/-- The existing geometric cap repair consumes the preparation law:
any compatible five-vertex witness can follow its exterior repair and
reach the partial restriction of the reconstructed whole colouring. -/
theorem prepared_cap_repair (l : Fin 3) (C : exterior.Coloring Color)
    (base : ∀ i, C (port i) = StripCapEdgeRelease.boundary l i)
    (old : partialMap.Coloring Color) (hold : old.comp observe = C) :
    ∃ D : exterior.Coloring Color, Nonempty (History C D) ∧
      ∃ K : ambient.Coloring Color, Nonempty (History old (K.comp ambientReading)) ∧
        ∀ v, K (includeExterior v) = D v := by
  obtain ⟨_,_,D,h,_,K,outside⟩ := StripCapEdgeExample.whole_repair l C base
  have target : (K.comp ambientReading).comp observe = D := by
    apply DFunLike.ext
    exact outside
  exact ⟨D,⟨h⟩,K,lift_actual h old (K.comp ambientReading) hold target,outside⟩

end FourColor.StripSpinePreparationExample
