import Mettapedia.GraphTheory.FourColor.ZigzagTwoRowExteriorComponents
import Mettapedia.GraphTheory.FourColor.ZigzagTwoRowShortFaceReturn
import Mettapedia.GraphTheory.FourColor.LiteralCapSlab
import Mettapedia.GraphTheory.FourColor.SerialTwoRowDeletion

/-! # Joint stopping by removing both rows and wiring the actual shores

The retained caps may have arbitrary interiors. Separation is recorded on
their original vertices, while two- or three-step boundary paths determine
the new partners. Source connectedness supplies port visibility and the
boundary paths then supply both connected shores. The smaller map retains
every cap dart and its rotation, and pairs the exposed ports directly.
Every proper smaller colouring reconstructs the whole two-row source.

This is a guarded geometric law. Supply of such caps and native terminal
colourings in a wider geometric class remain separate obligations.
-/

namespace Mettapedia.GraphTheory.FourColor.JointStoppingSeamReduction

open GoertzelV24OpenTangleComposition GoertzelV24CompositeSeamMultigraph
open GoertzelV24BoundaryEssentialGluing BoundaryConnectivity
open GoertzelV24TwoEdgeCutMinimality GoertzelV24FaceDualConnectedness
open OpenTangleBoundaryConnectivity OpenTangleMarkedFace OpenTanglePortReplacement
open SerialTangleSmallCutTransfer SerialTangleFaceTransfer SerialTangleFaceCode
open PermutationFirstReturnRestriction ZigzagRing ShiftedWiring.Geometry
open SerialTwoRowDeletion GoertzelV24RotationSpliceConstructor

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable (k : Nat) [NeZero k]
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  (caps : OpenTangleData V I (Fin k ⊕ Fin k))

/-- A bounded observation of actual darts, with no search for a colouring. -/
def PortReturn (b : Fin k ⊕ Fin k) : Prop :=
  match openPhi caps (.inr b) with
  | .inr _ => False
  | .inl a => match openPhi caps (.inl a) with
    | .inr c => c = (boundaryPerm k).symm b
    | .inl c => openPhi caps (.inl c) = .inr ((boundaryPerm k).symm b)

/-- Only port equality is decided; no enumeration of interior darts is needed. -/
instance portReturnDecidable (b : Fin k ⊕ Fin k) : Decidable (PortReturn k caps b) := by
  unfold PortReturn
  split
  · exact isFalse id
  · split
    · exact inferInstanceAs (Decidable (_ = _))
    · cases h : openPhi caps (.inl _) with
      | inl d => exact isFalse (fun eq => Sum.inl_ne_inr eq)
      | inr d =>
        exact decidable_of_iff (d = (boundaryPerm k).symm b)
          (by simp only [Sum.inr.injEq])

attribute [local instance] Classical.propDecidable tubeVertexFintype tubeInteriorFintype

omit [Fintype V] [DecidableEq V] in
/-- The observed short paths give the exact boundary-return permutation. -/
theorem return_eq (short : ∀ b, PortReturn k caps b) :
    returnCode caps = (boundaryPerm k)⁻¹ := by
  ext b
  have hs := short b
  unfold PortReturn at hs
  generalize h1 : openPhi caps (.inr b) = d at hs
  cases d with
  | inr c => exact hs.elim
  | inl a =>
    change (match openPhi caps (.inl a) with
      | .inr c => c = (boundaryPerm k).symm b
      | .inl c => openPhi caps (.inl c) = .inr ((boundaryPerm k).symm b)) at hs
    generalize h2 : openPhi caps (.inl a) = e at hs
    have arc : ∃ n, ReturnArc (openPhi caps) Boundary (.inr b)
        (.inr ((boundaryPerm k).symm b)) n := by
      cases e with
      | inr c =>
        subst c
        refine ⟨2, by omega, ?_, ?_⟩
        · simp only [pow_succ', pow_zero, Equiv.Perm.mul_apply,
            Equiv.Perm.one_apply, h1, h2]
        · intro n hn hlt
          obtain rfl : n = 1 := by omega
          simp only [pow_one, h1, Boundary]
          exact id
      | inl c =>
        refine ⟨3, by omega, ?_, ?_⟩
        · simp only [pow_succ', pow_zero, Equiv.Perm.mul_apply,
            Equiv.Perm.one_apply, h1, h2, hs]
        · intro n hn hlt
          have cases : n = 1 ∨ n = 2 := by omega
          rcases cases with rfl | rfl <;>
            simp only [pow_succ', pow_zero, Equiv.Perm.mul_apply,
              Equiv.Perm.one_apply, h1, h2, Boundary] <;> exact id
    obtain ⟨n, hn⟩ := arc
    have ret := nextHit_eq_of_returnArc (openPhi caps) Boundary
      ⟨.inr b, trivial⟩ ⟨.inr ((boundaryPerm k).symm b), trivial⟩ hn
    exact congrArg (boundaryCoordinate I (Fin k ⊕ Fin k)) ret

theorem visible (connected : (rotationPrimalGraph (original k caps)).Connected) :
    PortVisible (sideMultigraph caps) caps.boundaryVert := by
  have h := (composite_connected_iff_glue caps (asOpen (tube k 1).data)
    (Equiv.refl _)).mp connected
  exact visible_left_of_connected (sideMultigraph caps)
    (sideMultigraph (asOpen (tube k 1).data)) caps.boundaryVert
    (fun b => (asOpen (tube k 1).data).boundaryVert b) (.inl 0) h

/-- The complete actual exterior is retained; no shore connectivity is assumed. -/
def shores (shore : LiteralCapSlab.Shore caps) (short : ∀ b, PortReturn k caps b)
    (connected : (rotationPrimalGraph (original k caps)).Connected) : TwoShores k caps :=
  twoShores_of_return k caps (fun v => decide (¬ shore.inside v))
    (fun e => by
      change decide (¬ shore.inside (caps.interiorVert e.2.choose)) =
        decide (¬ shore.inside (caps.interiorVert (caps.interiorAlpha e.2.choose)))
      by_cases hi : shore.inside (caps.interiorVert e.2.choose)
      · have ha := (shore.edge e.2.choose).mp hi
        simp only [hi, ha, not_true_eq_false, decide_false]
      · have ha : ¬ shore.inside (caps.interiorVert (caps.interiorAlpha e.2.choose)) :=
          fun h => hi ((shore.edge e.2.choose).mpr h)
        simp only [hi, ha, not_false_eq_true, decide_true])
    (fun i => by simp only [shore.left i, not_true_eq_false, decide_false])
    (fun i => decide_eq_true (shore.right i))
    (visible k caps connected) (return_eq k caps short)

/-- All original cap vertices and complete stars survive the literal wiring. -/
def retainedStars (separated : Separated k caps) :
    RetainedStars (original k caps) (closed k caps separated) where
  vertex := Sum.inl
  dart := oldExterior k caps
  vertex_injective := Sum.inl_injective
  dart_injective := composeDartEquiv.injective.comp Sum.inl_injective
  incidence := by
    intro d
    change (caps.composeData (asOpen (tube k 1).data) (Equiv.refl _)).vertOf
      (composeDartEquiv (.inl d)) = Sum.inl ((raw k caps).vertOf d)
    rw [GoertzelV24OpenTangleComposition.OpenTangleData.composeData_vertOf_composeDartEquiv,
      raw_vertex]
    cases d <;> rfl
  rotation := by
    intro d
    change (caps.composeData (asOpen (tube k 1).data) (Equiv.refl _)).rho
      (composeDartEquiv (.inl d)) = composeDartEquiv (.inl (caps.rho d))
    rw [GoertzelV24OpenTangleComposition.OpenTangleData.composeData_rho_apply]
    simp only [Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]
  complete := by
    intro d
    obtain ⟨x, rfl⟩ := composeDartEquiv.surjective d
    change (∃ v, (caps.composeData (asOpen (tube k 1).data) (Equiv.refl _)).vertOf
      (composeDartEquiv x) = Sum.inl v) ↔ ∃ e, oldExterior k caps e = composeDartEquiv x
    rw [GoertzelV24OpenTangleComposition.OpenTangleData.composeData_vertOf_composeDartEquiv]
    cases x with
    | inl d =>
      exact ⟨fun _ => ⟨d,rfl⟩, fun _ => ⟨caps.vertOf d,rfl⟩⟩
    | inr d =>
      constructor
      · rintro ⟨v, h⟩
        exact (Sum.inr_ne_inl h).elim
      · rintro ⟨e, h⟩
        exact (Sum.inl_ne_inr (composeDartEquiv.injective h)).elim
  retained_edge := by
    intro d e h
    cases d with
    | inl i =>
      change composeDartEquiv (.inl (.inl (caps.interiorAlpha i))) =
        composeDartEquiv (.inl e) at h
      exact Sum.inl.inj (composeDartEquiv.injective h)
    | inr b =>
      change composeDartEquiv (.inr (.inr b)) = composeDartEquiv (.inl e) at h
      exact (Sum.inr_ne_inl (composeDartEquiv.injective h)).elim

abbrev smaller (shore : LiteralCapSlab.Shore caps) (short : ∀ b, PortReturn k caps b)
    (source : BridgelessSphericalCubicMapData (original k caps)) :=
  closed k caps (shores k caps shore short source.primalConnected).separated

/-- A cap witness satisfying the joint wire equation descends to the actual
terminal map, without introducing an auxiliary identification graph. -/
theorem terminal_colour (shore : LiteralCapSlab.Shore caps)
    (short : ∀ b, PortReturn k caps b)
    (source : BridgelessSphericalCubicMapData (original k caps))
    (c : I ⊕ (Fin k ⊕ Fin k) → Color)
    (hc : OpenTangleClosedWitness.IsColor caps c)
    (joint : ∀ i, c (.inr (.inr i)) = c (.inr (.inl (i+1)))) :
    RotationSystemTaitColorable (smaller k caps shore short source) := by
  let next := data k caps (shores k caps shore short source.primalConnected).separated
  have flip : ∀ d, c (next.alpha d) = c d := by
    rintro (i | (i | i))
    · exact hc.1 i
    · change c (.inr (.inr (wireMatching k i))) = c (.inr (.inl i))
      have offset : wireMatching k i + 1 = i := by simp [wireMatching, Equiv.addRight]
      simpa only [offset] using joint (wireMatching k i)
    · change c (.inr (.inl ((wireMatching k).symm i))) = c (.inr (.inr i))
      simpa [wireMatching, Equiv.addRight] using (joint i).symm
  have proper : ∀ {d e}, next.vertOf d = next.vertOf e → d ≠ e → c d ≠ c e := by
    intro d e hv hne
    apply hc.2.1 _ hne
    change (raw k caps).vertOf d = (raw k caps).vertOf e at hv
    simpa only [raw_vertex] using hv
  exact ⟨next.descendedColoring c flip proper,
    next.descendedColoring_isTait c flip proper hc.2.2⟩

/-- Strict whole-map stopping, for every proper smaller-map colouring. -/
theorem reducing_stop (large : 3 ≤ k) (shore : LiteralCapSlab.Shore caps)
    (short : ∀ b, PortReturn k caps b)
    (source : BridgelessSphericalCubicMapData (original k caps)) :
    Nonempty (RetainedStars (original k caps) (smaller k caps shore short source)) ∧
    BridgelessSphericalCubicMapData (smaller k caps shore short source) ∧
    Fintype.card V < Fintype.card (V ⊕ (tube k 1).V) ∧
    (∀ c : (smaller k caps shore short source).EdgeColoring Color,
      (smaller k caps shore short source).IsTaitEdgeColoring c →
      ∃ full : (original k caps).EdgeColoring Color,
        (original k caps).IsTaitEdgeColoring full ∧
        ∀ d, full ((original k caps).edgeOf (oldExterior k caps d)) =
          c ((smaller k caps shore short source).edgeOf d)) := by
  let H := shores k caps shore short source.primalConnected
  have h := strict_reduction k caps large H (return_eq k caps short) source
  exact ⟨⟨retainedStars k caps H.separated⟩, h.2.1, h.1,
    reconstruct_colour k caps large H.separated⟩

end
end Mettapedia.GraphTheory.FourColor.JointStoppingSeamReduction
