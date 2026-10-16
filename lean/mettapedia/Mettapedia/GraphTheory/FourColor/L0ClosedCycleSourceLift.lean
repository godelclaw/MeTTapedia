import Mettapedia.GraphTheory.FourColor.L0JointCycleSwitch
import Mettapedia.GraphTheory.Kempe.Symm

/-! # A closed exterior switch is one actual full-source switch

Complete readings identify the changed set with the original closed
component. Properness prevents that set from containing only part of a
source component; exterior connectivity prevents it from containing
several source components. Thus the existing spherical face-potential
and component-separation laws apply to this very switch.
-/

namespace Mettapedia.GraphTheory.FourColor.L0ClosedCycleSourceLift

open GoertzelV24OpenTangleComposition GoertzelV24PortTangleGluing
open GoertzelV24PortTangleGluing.PortTangle GoertzelV24PortTangleCutParity
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24HexagonPairingTargetAwareBoundary
open L0JointCycleSwitch L0PhysicalCircuitCount FullereneL0ColourContract
open L0SewnCircuitCount (source outside pathColors)

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem color_swap_eq (a b x : Color) : Color.swap a b x = Equiv.swap a b x := by
  by_cases h : x = a
  · subst x; simp
  · by_cases k : x = b
    · subst x; simp
    · simp [Color.swap,Equiv.swap_apply_def,h,k]

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  (O : OpenTangleData V I (Fin 6))

abbrev observedEdge (x : I ⊕ Fin 6) := (source O).edgeOf (composeDartEquiv (.inl x))

private theorem observed_vertex (x : I ⊕ Fin 6) :
    (source O).vertOf (composeDartEquiv (.inl x)) = Sum.inl ((outside O).vert x) := by
  cases x <;> rfl

private theorem observed_alpha (i : I) :
    observedEdge O (.inl ((outside O).alpha i)) = observedEdge O (.inl i) :=
  (source O).edge_alpha (composeDartEquiv (.inl (.inl i)))

variable (c : Coloring (outside O)) (after : Bool)
  (C : (source O).EdgeColoring Color)
  (readC : ∀ x, C ((source O).edgeOf (composeDartEquiv x)) =
    Sum.elim c.color (oldField (fieldWord after) pathColors).color x)

include readC in
theorem connected_maps_to_one_source_component (pair : TaitColorPair)
    (root : I ⊕ Fin 6) (active : pairActiveDart c pair root)
    (x : I ⊕ Fin 6) (connected : KempeConnected (outside O) c pair root x) :
    let rootActive : observedEdge O root ∈ C.bicoloredSet pair.colors.1 pair.colors.2 := by
      change C (observedEdge O root) = _ ∨ C (observedEdge O root) = _
      rw [readC (.inl root)]
      exact active
    observedEdge O x ∈ C.kempeComponentSet pair.colors.1 pair.colors.2
      ((C.bicoloredSubgraph pair.colors.1 pair.colors.2).connectedComponentMk
        ⟨observedEdge O root,rootActive⟩) := by
  classical
  have sourceActive (x) (hx : pairActiveDart c pair x) :
      observedEdge O x ∈ C.bicoloredSet pair.colors.1 pair.colors.2 := by
    change C (observedEdge O x) = _ ∨ C (observedEdge O x) = _
    rw [readC (.inl x)]
    exact hx
  let label (x : I ⊕ Fin 6) := if hx : pairActiveDart c pair x then
    some ((C.bicoloredSubgraph pair.colors.1 pair.colors.2).connectedComponentMk
      ⟨observedEdge O x,sourceActive x hx⟩) else none
  have step (x y) (wire : KempeStep (outside O) c pair x y) : label x = label y := by
    simp only [label,dite_eq_left wire.1,dite_eq_left wire.2.1]
    apply congrArg some
    by_cases same : observedEdge O x = observedEdge O y
    · exact congrArg _ (Subtype.ext same)
    · apply SimpleGraph.ConnectedComponent.sound
      apply SimpleGraph.Adj.reachable
      change (source O).edgeAdjacencyGraph.Adj (observedEdge O x) (observedEdge O y)
      rcases wire.2.2 with based | ⟨i,rfl,rfl⟩
      · refine ⟨same,(source O).vertOf (composeDartEquiv (.inl x)),?_,?_⟩
        · exact (source O).mem_endpoints_iff.mpr
            ⟨composeDartEquiv (.inl x),(source O).mem_dartsOn.mpr rfl,rfl⟩
        · rw [observed_vertex, based, ← observed_vertex]
          exact (source O).mem_endpoints_iff.mpr
            ⟨composeDartEquiv (.inl y),(source O).mem_dartsOn.mpr rfl,rfl⟩
      · exact (same (observed_alpha O i).symm).elim
  have preserve (a b) (joined : KempeConnected (outside O) c pair a b) : label a = label b := by
    induction joined with
    | rel a b wire => exact step a b wire
    | refl => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b d _ _ ih ih' => exact ih.trans ih'
  have labels := preserve root x connected
  have xActive := pairActiveDart_of_kempeConnected (outside O) c pair active connected
  have components := Option.some.inj (by
    simpa only [label,dite_eq_left active,dite_eq_left xActive] using labels)
  exact ⟨sourceActive x xActive,components.symm⟩

include readC in
/-- The literal exterior component lifts to exactly one source component,
and the supplied second completion is precisely its ordinary Kempe switch. -/
theorem closed_component_is_single_source_switch (pair : TaitColorPair)
    (root : I ⊕ Fin 6) (active : pairActiveDart c pair root)
    (noPort : ∀ p, ¬ KempeConnected (outside O) c pair root (.inr p))
    (D : (source O).EdgeColoring Color)
    (readD : ∀ x, D ((source O).edgeOf (composeDartEquiv x)) =
      Sum.elim (componentSwitch (outside O) c pair root active).color
        (oldField (fieldWord after) pathColors).color x) :
    ∃ K : (C.bicoloredSubgraph pair.colors.1 pair.colors.2).ConnectedComponent,
      (∀ e, e ∈ C.kempeComponentSet pair.colors.1 pair.colors.2 K ↔ D e ≠ C e) ∧
      D = C.swapOnKempeComponent pair.colors.1 pair.colors.2 K := by
  classical
  have partialSwap : ∀ e, D e = C e ∨ D e = Equiv.swap pair.colors.1 pair.colors.2 (C e) := by
    apply RotationPartialSwapParity.partialSwap_of_readings _ (L0ClosedComponentSupply.source_edge_surjective O)
      C D _ _ pair.colors.1 pair.colors.2 readC readD
    rintro (x | y)
    · change (if KempeConnected (outside O) c pair root x then
          Color.swap pair.colors.1 pair.colors.2 (c.color x) else c.color x) = c.color x ∨
        (if KempeConnected (outside O) c pair root x then
          Color.swap pair.colors.1 pair.colors.2 (c.color x) else c.color x) =
            Equiv.swap pair.colors.1 pair.colors.2 (c.color x)
      split_ifs
      · exact .inr (color_swap_eq _ _ _)
      · exact .inl rfl
    · exact .inl rfl
  have rootActive : observedEdge O root ∈ C.bicoloredSet pair.colors.1 pair.colors.2 := by
    change C (observedEdge O root) = _ ∨ C (observedEdge O root) = _
    rw [readC (.inl root)]
    exact active
  let K := (C.bicoloredSubgraph pair.colors.1 pair.colors.2).connectedComponentMk
    ⟨observedEdge O root,rootActive⟩
  have changed : D (observedEdge O root) ≠ C (observedEdge O root) := by
    rw [readC (.inl root),readD (.inl root)]
    change (componentSwitch (outside O) c pair root active).color root ≠ c.color root
    rw [show (componentSwitch (outside O) c pair root active).color root =
      Color.swap pair.colors.1 pair.colors.2 (c.color root) from
      switchRegion_color_of_mem _ c pair _ _ (Relation.EqvGen.refl root)]
    have ne : pair.colors.1 ≠ pair.colors.2 := by cases pair <;> decide +kernel
    rcases active with h | h
    · rw [h,Color.swap_eq_left]; exact ne.symm
    · rw [h,Color.swap_eq_right]; exact ne
  have forward : ∀ e, e ∈ C.kempeComponentSet pair.colors.1 pair.colors.2 K → D e ≠ C e :=
    C.component_changed_of_pointwise_swap D _ _ partialSwap changed rootActive
  have backward (e) (he : D e ≠ C e) : e ∈ C.kempeComponentSet pair.colors.1 pair.colors.2 K := by
    obtain ⟨x,rfl⟩ := L0ClosedComponentSupply.source_edge_surjective O e
    rw [readC,readD] at he
    rcases x with x | y
    · by_cases selected : KempeConnected (outside O) c pair root x
      · rcases x with i | p
        · exact connected_maps_to_one_source_component O c after C readC pair root active (.inl i) selected
        · exact (noPort p selected).elim
      · exact (he (switchRegion_color_of_not_mem _ c pair _ _ selected)).elim
    · exact (he rfl).elim
  refine ⟨K,fun e => ⟨forward e,backward e⟩,?_⟩
  apply DFunLike.ext
  intro e
  by_cases selected : e ∈ C.kempeComponentSet pair.colors.1 pair.colors.2 K
  · rw [C.swapOnKempeComponent_apply_of_mem selected]
    exact (partialSwap e).resolve_left (forward e selected)
  · rw [C.swapOnKempeComponent_apply_of_not_mem selected]
    exact Classical.byContradiction (fun changed => selected (backward e changed))

end
end Mettapedia.GraphTheory.FourColor.L0ClosedCycleSourceLift
