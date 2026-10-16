import Mettapedia.GraphTheory.FourColor.L0SewnCircuitCount
import Mettapedia.GraphTheory.FourColor.RotationPartialSwapParity
import Mettapedia.GraphTheory.FourColor.OpenTangleVertexReflection

/-! # Permanent source locks force a closed exterior Kempe component

The canonical source and its marked red/blue branch complete with the
same three path-edge colours. If all exterior components met the ports,
their full-source formation counts would be five and six. The two full
colourings differ by a proper partial red/blue transposition. Spherical
formation parity forbids that change. Hence a permanently avoiding class
supplies a reachable field with a genuine boundary-free component.

The component need not be facial, short, or useful for an unlocking
exchange. This is a necessary geometric supply theorem, not L₀ repair.
-/

namespace Mettapedia.GraphTheory.FourColor.L0ClosedComponentSupply

open Color FullereneL0ColourContract FullereneL0Geometry L0PathCircuitCount L0PhysicalCircuitCount
open L0CanonicalExchangeLocks L0CanonicalSourceField L0CanonicalObstruction L0RimCoclosure
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24PortTanglePhysicalKempeClosure GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24PhysicalKempeNoncrossingClosure PortTangleKempeHistory
open GoertzelV24KauffmanParity GoertzelV24TwoEdgeCutMinimality GoertzelV24OrbitFaceTwoSided
open L0SewnCircuitCount (source outside pathColors)

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem path_extension : ∀ after, OldExtension (fieldWord after) pathColors := by
  decide +kernel

private theorem port_partial_swap : ∀ p : Fin 6,
    fieldWord true p = fieldWord false p ∨
      fieldWord true p = Equiv.swap red blue (fieldWord false p) := by decide +kernel

private theorem rb_valid : ValidColorPair red blue := by
  unfold ValidColorPair
  decide +kernel

private theorem color_swap_eq (a b x : Color) : Color.swap a b x = Equiv.swap a b x := by
  by_cases h : x = a
  · subst x; simp
  · by_cases k : x = b
    · subst x; simp
    · simp [Color.swap,Equiv.swap_apply_def,h,k]

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  (O : OpenTangleData V I (Fin 6))

theorem complete (c : Coloring (outside O)) (proper : IsProper c) (after : Bool)
    (shape : word c = fieldWord after) :
    ∃ C : (source O).EdgeColoring Color, (source O).IsTaitEdgeColoring C ∧
      ∀ d, C ((source O).edgeOf (composeDartEquiv d)) =
        Sum.elim c.color (oldField (fieldWord after) pathColors).color d := by
  have hl : OpenTangleClosedWitness.IsColor O c.color :=
    ⟨c.invariant,fun hv ne => proper.2 _ _ hv ne,proper.1⟩
  have hp := (old_proper_iff (fieldWord after) pathColors).mpr (path_extension after)
  have hr : OpenTangleClosedWitness.IsColor tree (oldField (fieldWord after) pathColors).color := by
    refine ⟨(oldField _ _).invariant,?_,hp.1⟩
    intro d e hv ne
    change (ofOpenTangleData tree).vert d = (ofOpenTangleData tree).vert e at hv
    rw [tree_reduct] at hv
    exact hp.2 d e hv ne
  exact OpenTangleClosedWitness.glueOpen_full O tree (Equiv.refl _) _ _ hl hr
    (fun p => congrFun shape p)

theorem transparent_formation_count (cubic : (source O).IsCubic)
    (c : Coloring (outside O)) (proper : IsProper c) (after : Bool)
    (shape : word c = fieldWord after)
    (mates : ∀ pair, physicalMate (outside O)
      (isCubic_ofOpenTangleData O (OpenTangleVertexReflection.exterior_isCubic O tree
        (Equiv.refl _) cubic)) c proper pair = fieldMate after pair)
    (C : (source O).EdgeColoring Color) (cp : (source O).IsTaitEdgeColoring C)
    (read : ∀ d, C ((source O).edgeOf (composeDartEquiv d)) =
      Sum.elim c.color (oldField (fieldWord after) pathColors).color d)
    (visible : ∀ pair, PortTangleCircuitMultigraph.AllMeetBoundary (outside O) c (pairOf pair)) :
    formationCurveCount C red blue purple = if after then 6 else 5 := by
  let oc := isCubic_ofOpenTangleData O (OpenTangleVertexReflection.exterior_isCubic O tree
    (Equiv.refl _) cubic)
  have each (p : Fin 3) := (L0SewnCircuitCount.source_count O c after C read cubic cp shape p).trans
    (L0PhysicalCircuitCount.source_count (outside O) oc c proper after shape mates p (visible p))
  have h0 := each 0
  have h1 := each 1
  have h2 := each 2
  change bicoloredComponentCount C red blue = expectedCount after 0 at h0
  change bicoloredComponentCount C red purple = expectedCount after 1 at h1
  change bicoloredComponentCount C blue purple = expectedCount after 2 at h2
  unfold formationCurveCount
  rw [h0,h1,h2]
  cases after <;> decide +kernel

theorem source_switch_pointwise (cubic : GoertzelV24PortTangleCutParity.IsCubic (outside O))
    (c : Coloring (outside O)) (proper : IsProper c) (d : I ⊕ Fin 6) :
    (sourceSwitch (outside O) cubic c proper false).color d = c.color d ∨
      (sourceSwitch (outside O) cubic c proper false).color d =
        Equiv.swap red blue (c.color d) := by
  classical
  let selected := selectedPhysicalComponents (outside O) c .redBlue
    {0,physicalMate (outside O) cubic c proper .redBlue 0} d
  change (if selected then Color.swap red blue (c.color d) else c.color d) = c.color d ∨
    (if selected then Color.swap red blue (c.color d) else c.color d) = Equiv.swap red blue (c.color d)
  split_ifs
  · exact .inr (color_swap_eq _ _ _)
  · exact .inl rfl

theorem source_edge_surjective :
    Function.Surjective (fun x => (source O).edgeOf (composeDartEquiv x)) := by
  intro e
  obtain ⟨dart,hd⟩ := GoertzelV24RotationMultigraphAdapter.exists_dart (source O) e
  obtain ⟨x,rfl⟩ := composeDartEquiv.surjective dart
  exact ⟨x,hd⟩

private theorem path_field_partial : ∀ x : OldD,
    (oldField (fieldWord true) pathColors).color x = (oldField (fieldWord false) pathColors).color x ∨
    (oldField (fieldWord true) pathColors).color x =
      Equiv.swap red blue ((oldField (fieldWord false) pathColors).color x) := by
  rintro (⟨i,b⟩ | p)
  · exact .inl rfl
  · exact port_partial_swap p

/-- The two proper completions differ by one fixed partial transposition;
no successful colouring or component history is postulated. -/
theorem completed_partial_swap (c d : Coloring (outside O))
    (partialSwap : ∀ x, d.color x = c.color x ∨ d.color x = Equiv.swap red blue (c.color x))
    (C D : (source O).EdgeColoring Color)
    (readC : ∀ d, C ((source O).edgeOf (composeDartEquiv d)) =
      Sum.elim c.color (oldField (fieldWord false) pathColors).color d)
    (readD : ∀ x, D ((source O).edgeOf (composeDartEquiv x)) =
      Sum.elim d.color
        (oldField (fieldWord true) pathColors).color x) :
    ∀ e, D e = C e ∨ D e = Equiv.swap red blue (C e) :=
  RotationPartialSwapParity.partialSwap_of_readings _ (source_edge_surjective O) C D _ _ red blue
    readC readD (RotationPartialSwapParity.sum_partialSwap _ _ _ _ red blue partialSwap path_field_partial)

/-- A permanent class supplies a reachable proper source-path field and
an actual active component with no boundary port. Sphericity is essential. -/
theorem trapped_class_supplies_closed_component
    (injective : Function.Injective (source O).endpoints)
    (sphere : BridgelessSphericalCubicMapData (source O))
    (twoSided : OrbitFacesTwoSided (source O))
    (initial : Coloring (outside O)) (proper : IsProper initial)
    (noncrossing : ∀ (c : Coloring (outside O)) (hc : IsProper c) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) (outside O)
        (isCubic_ofOpenTangleData O (OpenTangleVertexReflection.exterior_isCubic O tree
          (Equiv.refl _) sphere.spherical.cubic)) c hc pair))
    (trapped : ∀ last, History (outside O) initial last → ¬ Ready (word last)) :
    ∃ after : Bool, ∃ c : Coloring (outside O),
      History (outside O) initial c ∧ IsProper c ∧ word c = fieldWord after ∧
      ∃ pair d, pairActiveDart c pair d ∧
        ∀ p : Fin 6, ¬ KempeConnected (outside O) c pair d (.inr p) := by
  classical
  let cubic := sphere.spherical.cubic
  let oc := isCubic_ofOpenTangleData O (OpenTangleVertexReflection.exterior_isCubic O tree
    (Equiv.refl _) cubic)
  obtain ⟨c,cp,hc,shape,_,mates,branches⟩ :=
    trapped_class_supplies_exchange_locks (outside O) oc initial proper noncrossing trapped
  obtain ⟨dp,hd,wordD,matesD⟩ := branches false
  let d := sourceSwitch (outside O) oc c cp false
  obtain ⟨C,hC,readC⟩ := complete O c cp false shape
  obtain ⟨D,hD,readD⟩ := complete O d dp true wordD
  by_contra none
  have visible (last : Coloring (outside O)) (history : History (outside O) initial last)
      (hp : IsProper last) (after : Bool) (shape : word last = fieldWord after) (pair : Fin 3) :
      PortTangleCircuitMultigraph.AllMeetBoundary (outside O) last (pairOf pair) := by
    intro root active
    have meets : ∃ p, KempeConnected (outside O) last (pairOf pair) root (.inr p) := by
      by_contra! noPort
      exact none ⟨after,last,history,hp,shape,pairOf pair,root,active,noPort⟩
    obtain ⟨p,connected⟩ := meets
    exact ⟨p,pairActiveDart_of_kempeConnected (outside O) last (pairOf pair) active connected,connected⟩
  have before := transparent_formation_count O cubic c cp false shape mates C hC readC
    (visible c hc cp false shape)
  have after := transparent_formation_count O cubic d dp true wordD matesD D hD readD
    (visible d (History.trans (outside O) hc hd) dp true wordD)
  have parity := RotationPartialSwapParity.pointwise (source O) injective sphere twoSided
    rb_valid C D hC
    (completed_partial_swap O c d (source_switch_pointwise O oc c cp) C D readC readD)
  change formationCurveCount D red blue purple % 2 = formationCurveCount C red blue purple % 2 at parity
  rw [before,after] at parity
  norm_num at parity

end
end Mettapedia.GraphTheory.FourColor.L0ClosedComponentSupply
