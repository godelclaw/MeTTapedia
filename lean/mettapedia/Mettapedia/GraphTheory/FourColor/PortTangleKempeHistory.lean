import Mettapedia.GraphTheory.FourColor.GoertzelV24PortTanglePhysicalKempeClosure

/-! # Finite recolouring histories on a literal port tangle

Every step switches a saturated union of components of the current
bichromatic dart web. Histories retain their complete intermediate colourings;
boundary observations do not replace those witnesses. Their composition and
properness laws hold at arbitrary interface width.
-/

namespace Mettapedia.GraphTheory.FourColor.PortTangleKempeHistory

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24PortTangleCutParity GoertzelV24HexagonPairingTargetAwareBoundary

universe u
variable {V I P : Type u} (T : PortTangle V I P)

/-- A finite sequence of actual saturated-region switches, including its
complete intermediate colouring at every step. -/
inductive History : Coloring T → Coloring T → Prop
  | nil (c : Coloring T) : History c c
  | step {first current : Coloring T} (previous : History first current)
      (pair : TaitColorPair) (selected : I ⊕ P → Prop) [DecidablePred selected]
      (region : KempeRegion T current pair selected) :
      History first (switchRegion T current pair selected region)

theorem History.trans {a b c : Coloring T}
    (first : History T a b) (second : History T b c) : History T a c := by
  induction second with
  | nil => exact first
  | step previous pair selected region ih => exact .step ih pair selected region

theorem History.isProper {a b : Coloring T}
    (history : History T a b) (proper : IsProper a) : IsProper b := by
  induction history with
  | nil => exact proper
  | step previous pair selected region ih =>
      exact switchRegion_isProper T _ ih pair selected region

/-- All active components, including closed components, form one valid region. -/
theorem globalRegion (c : Coloring T) (pair : TaitColorPair) :
    KempeRegion T c pair (pairActiveDart c pair) where
  active _ h := h
  alpha_closed := pairActiveDart_alpha_iff T c pair
  vertex_closed _ _ ha hb _ := iff_of_true ha hb

noncomputable def globalSwitch (c : Coloring T) (pair : TaitColorPair) : Coloring T := by
  classical
  exact switchRegion T c pair (pairActiveDart c pair) (globalRegion T c pair)

theorem swap_inactive (pair : TaitColorPair) (x : Color)
    (inactive : ¬pairActiveColor pair x) :
    Color.swap pair.colors.1 pair.colors.2 x = x := by
  exact Color.swap_ne _ _ _ (fun h => inactive (Or.inl h))
    (fun h => inactive (Or.inr h))

theorem globalSwitch_color (c : Coloring T) (pair : TaitColorPair) (d : I ⊕ P) :
    (globalSwitch T c pair).color d =
      Color.swap pair.colors.1 pair.colors.2 (c.color d) := by
  classical
  by_cases h : pairActiveDart c pair d
  · simp [globalSwitch, switchRegion, h]
  · simp only [globalSwitch, switchRegion, ite_eq_right h]
    exact (swap_inactive pair _ h).symm

theorem globalSwitch_history (c : Coloring T) (pair : TaitColorPair) :
    History T c (globalSwitch T c pair) := by
  classical
  exact .step (.nil c) pair _ (globalRegion T c pair)

section Finite
variable [Fintype V] [Fintype I] [Fintype P]
  [DecidableEq V] [DecidableEq I] [DecidableEq P]

/-- Switch the actual components meeting the selected active ports. -/
noncomputable def boundarySwitch (c : Coloring T) (pair : TaitColorPair)
    (selected : Finset P) : Coloring T :=
  switchRegion T c pair (selectedPhysicalComponents T c pair selected)
    (selectedPhysicalComponents_kempeRegion T c pair selected)

theorem boundarySwitch_history (c : Coloring T) (pair : TaitColorPair)
    (selected : Finset P) : History T c (boundarySwitch T c pair selected) :=
  .step (.nil c) pair _ (selectedPhysicalComponents_kempeRegion T c pair selected)

/-- Mate closure guarantees that the same complete physical switch realizes
exactly the specified boundary change. Inactive selected ports are unchanged. -/
theorem boundarySwitch_word (hcubic : IsCubic T) (c : Coloring T)
    (proper : IsProper c) (pair : TaitColorPair) (selected : Finset P)
    (closed : ∀ p, p ∈ selected ↔ physicalMate T hcubic c proper pair p ∈ selected) :
    word (boundarySwitch T c pair selected) =
      fun p => if p ∈ selected then
        Color.swap pair.colors.1 pair.colors.2 (word c p) else word c p := by
  classical
  funext p
  have h := selectedPhysicalComponents_boundary_iff T hcubic c proper pair
    selected closed p
  change (if selectedPhysicalComponents T c pair selected (.inr p) then
    Color.swap pair.colors.1 pair.colors.2 (word c p) else word c p) = _
  simp only [h]
  by_cases hp : p ∈ selected
  · by_cases ha : pairActiveDart c pair (.inr p)
    · simp [hp, ha]
    · simp only [hp, ha, and_false, ↓reduceIte]
      exact (swap_inactive pair _ ha).symm
  · simp [hp]

end Finite
end Mettapedia.GraphTheory.FourColor.PortTangleKempeHistory
