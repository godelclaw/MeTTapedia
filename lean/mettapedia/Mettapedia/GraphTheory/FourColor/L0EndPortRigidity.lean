import Mettapedia.GraphTheory.FourColor.L0MinimumMarkedRegion

/-! # Recolouring only the two marked ports cannot finish L₀

Cut parity forces any proper six-port field with the four middle colours
fixed to have one of the two canonical boundary words. Neither word is in
the finishing relation. The conclusion allows arbitrary changes to the
interior field, and does not require a Kempe history or a fixed colour pair.

Actual minimum-witness and component-switch consumers retain their whole
colourings. Such exchanges can still prepare a later boundary-reaching
move or reduce the marked area; direct finishing is excluded here.
-/

namespace Mettapedia.GraphTheory.FourColor.L0EndPortRigidity

open GoertzelV24OpenTangleComposition GoertzelV24PortTangleGluing
open GoertzelV24PortTangleGluing.PortTangle GoertzelV24PortTangleCutParity
open GoertzelV24PortTanglePhysicalKempeClosure GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24PortTangleCommonKempeWeb FullereneL0ColourContract
open GoertzelV24TwoEdgeCutMinimality GoertzelV24FaceOrbitIncidence
open L0PhysicalCircuitCount L0CanonicalObstruction L0CanonicalExchangeLocks
open L0RimCoclosure PortTangleKempeHistory L0MinimumMarkedRegion
open L0SewnCircuitCount (source outside)
open scoped BigOperators

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The original four middle observations are shared, not independently
selected from separate boundary supports. -/
def EndSupported {V I : Type} (T : PortTangle V I (Fin 6))
    (first last : Coloring T) : Prop :=
  ∀ p : Fin 6, p ≠ 0 → p ≠ 5 → word last p = word first p

theorem EndSupported.refl {V I : Type} (T : PortTangle V I (Fin 6)) (c : Coloring T) :
    EndSupported T c c := fun _ _ _ => rfl

theorem EndSupported.trans {V I : Type} (T : PortTangle V I (Fin 6))
    {a b c : Coloring T} (first : EndSupported T a b) (second : EndSupported T b c) :
    EndSupported T a c := fun p h0 h5 => (second p h0 h5).trans (first p h0 h5)

/-- Only nine nonzero endpoint pairs occur in this algebra argument;
there is no enumeration of interiors or independent colouring choices. -/
theorem canonical_of_middle (w : Word) (nonzero : ∀ p, w p ≠ 0)
    (parity : (∑ p, w p) = 0)
    (middle : ∀ p : Fin 6, p ≠ 0 → p ≠ 5 → w p = fieldWord false p) :
    ∃ after : Bool, w = fieldWord after := by
  have h1 := middle 1 (by decide) (by decide)
  have h2 := middle 2 (by decide) (by decide)
  have h3 := middle 3 (by decide) (by decide)
  have h4 := middle 4 (by decide) (by decide)
  have equation : w 0 + w 5 + purple = 0 := by
    calc
      _ = (w 0 + w 5) + (purple + purple) + (blue + red) := by simp
      _ = ∑ p, w p := by
        simp [Fin.sum_univ_succ, h1, h2, h3, h4, fieldWord, exteriorWord]
        abel
      _ = 0 := parity
  have endpoints : ∀ a b : Color, a ≠ 0 → b ≠ 0 → a + b + purple = 0 →
      (a = blue ∧ b = red) ∨ (a = red ∧ b = blue) := by decide +kernel
  rcases endpoints _ _ (nonzero 0) (nonzero 5) equation with ⟨h0,h5⟩ | ⟨h0,h5⟩
  · refine ⟨false, funext fun p => ?_⟩
    fin_cases p <;> simp_all [fieldWord, exteriorWord]
  · refine ⟨true, funext fun p => ?_⟩
    fin_cases p <;> simp_all [fieldWord, exchangeWord, exteriorWord]

theorem canonical_not_ready (after : Bool) : ¬ Ready (fieldWord after) := by
  have checked : ∀ a : Bool, ¬ FinishingTest (fieldWord a) := by decide +kernel
  exact fun h => checked after ((finishingTest_iff _).mpr h)

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  (T : PortTangle V I (Fin 6)) (cubic : GoertzelV24PortTangleCutParity.IsCubic T)

include cubic

/-- No choice of interior colouring can bypass the four-port restriction. -/
theorem proper_rechoice_not_ready (c d : Coloring T) (proper : IsProper d)
    (after : Bool) (shape : word c = fieldWord after)
    (supported : EndSupported T c d) : ¬ Ready (word d) := by
  obtain ⟨next, wordNext⟩ := canonical_of_middle (word d)
    (fun p => proper.1 (.inr p)) (sum_boundaryWord_eq_zero T cubic d proper)
    (fun p h0 h5 => (supported p h0 h5).trans ((congrFun shape p).trans (by
      cases after <;> fin_cases p <;> simp_all [fieldWord,exchangeWord,exteriorWord])))
  rw [wordNext]
  exact canonical_not_ready next

/-- A genuine successful history must finally change at least one of the
other four ordered ports, regardless of its length or interior choices. -/
theorem successful_history_changes_middle (c d : Coloring T) (proper : IsProper c)
    (after : Bool) (shape : word c = fieldWord after)
    (history : History T c d) (finish : Ready (word d)) :
    ∃ p : Fin 6, p ≠ 0 ∧ p ≠ 5 ∧ word d p ≠ word c p := by
  by_contra none
  push Not at none
  exact proper_rechoice_not_ready T cubic c d (history.isProper T proper)
    after shape (fun p h0 h5 => none p h0 h5) finish

/-- Actual saturated component unions supported away from the four middle
ports are included, with their complete proper successor field. -/
theorem switch_not_ready (c : Coloring T) (proper : IsProper c)
    (after : Bool) (shape : word c = fieldWord after)
    (pair : TaitColorPair) (selected : I ⊕ Fin 6 → Prop) [DecidablePred selected]
    (region : KempeRegion T c pair selected)
    (middle : ∀ p : Fin 6, p ≠ 0 → p ≠ 5 → ¬ selected (.inr p)) :
    ¬ Ready (word (switchRegion T c pair selected region)) :=
  proper_rechoice_not_ready T cubic c _
    (switchRegion_isProper T c proper pair selected region) after shape
    (fun p h0 h5 => switchRegion_color_of_not_mem T c pair selected region (middle p h0 h5))

variable (O : OpenTangleData V I (Fin 6))

omit T cubic in
/-- The actual canonical witness supplies the starting field. No trapped
class, minimum area, restricted surrounding face lengths or MCE is needed. -/
theorem witness_rechoice_not_ready
    (sphere : BridgelessSphericalCubicMapData (source O))
    (initial : Coloring (outside O)) (base : OrbitFace (source O))
    (w : Witness O initial base) (d : Coloring (outside O)) (proper : IsProper d)
    (supported : EndSupported (outside O) w.field d) : ¬ Ready (word d) :=
  proper_rechoice_not_ready (outside O) (L0AffectedClosedComponent.exteriorCubic O sphere)
    w.field d proper w.after w.shape supported

end Mettapedia.GraphTheory.FourColor.L0EndPortRigidity
