import Mettapedia.GraphTheory.FourColor.L0RimCoclosure

/-! # A boundary obstruction to interior preparation followed by one phase

The proper smaller-path word `purple, blue, red, blue, purple, red` cannot
reach the checked rim-finishing domain by one noncrossing component-union
phase. This holds for every current interior colouring with that boundary.
Consequently preparation which fixes the boundary cannot supply such a
finishing phase, regardless of its length or the closed components used.

This rules out that selection mechanism, not unrestricted L₀ repair.
-/

namespace Mettapedia.GraphTheory.FourColor.L0BoundaryMotionObstruction

open Color FullereneL0ColourContract L0RimCoclosure
open GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24PortTangleCutParity
open GoertzelV24PhysicalKempeNoncrossingClosure PortTangleKempeHistory

set_option maxHeartbeats 1600000

def lockedWord : Word := ![purple,blue,red,blue,purple,red]

theorem lockedWord_ne_zero (p : Fin 6) : lockedWord p ≠ 0 := by
  fin_cases p <;> decide +kernel

def lockedTaitWord : HexagonTaitWord := fun p => ⟨lockedWord p,lockedWord_ne_zero p⟩

theorem locked_extends_path : OldExtension lockedWord ![blue,red,purple] := by
  decide +kernel

/-- Only the sixteen shared seeds are considered when checking direct
extension. Completeness follows from the cubic incidence equations. -/
private def SeedReady (w : Word) : Prop :=
  (∃ s z, NewExtension w (seedEdges w s z)) ∨
    ∃ pair reversed kind, w = patternWord pair reversed kind
  deriving Decidable

private theorem seedReady_iff (w : Word) : SeedReady w ↔ Ready w := by
  constructor
  · rintro (⟨s,z,h⟩ | h)
    · exact Or.inl ⟨_,h⟩
    · exact Or.inr h
  · rintro (⟨x,h⟩ | h)
    · exact Or.inl ⟨x 7,x 8,by simpa only [← extension_seed h] using h⟩
    · exact Or.inr h

private def lockedMate (pair : TaitColorPair) (alternate : Bool) : Fin 6 → Fin 6 :=
  match pair with
  | .redBlue => if alternate then ![0,5,3,2,4,1] else ![0,2,1,5,4,3]
  | .redPurple => if alternate then ![5,1,4,3,2,0] else ![2,1,0,3,5,4]
  | .bluePurple => if alternate then ![4,3,2,1,0,5] else ![1,0,2,4,3,5]

private instance (pair : TaitColorPair) (mate : Fin 6 → Fin 6) :
    Decidable (IsActiveMatching lockedTaitWord pair mate) := by
  unfold IsActiveMatching activePort
  infer_instance

private instance (mate : Fin 6 → Fin 6) : Decidable (IsNoncrossingMatching mate) := by
  unfold IsNoncrossingMatching ChordsCross
  infer_instance

private theorem locked_permutation_matching :
    ∀ (pair : TaitColorPair) (mate : Equiv.Perm (Fin 6)),
      IsActiveMatching lockedTaitWord pair mate → IsNoncrossingMatching mate →
      ∃ alternate : Bool, ∀ p, mate p = lockedMate pair alternate p := by
  decide +kernel

theorem locked_matching_exhaustive (pair : TaitColorPair) (mate : Fin 6 → Fin 6)
    (matching : IsActiveMatching lockedTaitWord pair mate)
    (noncrossing : IsNoncrossingMatching mate) :
    ∃ alternate : Bool, mate = lockedMate pair alternate := by
  let perm : Equiv.Perm (Fin 6) := ⟨mate,mate,fun p => (matching p).2.1,
    fun p => (matching p).2.1⟩
  obtain ⟨alternate,same⟩ := locked_permutation_matching pair perm matching noncrossing
  exact ⟨alternate,funext same⟩

private theorem locked_plans_fail :
    ∀ (pair : TaitColorPair) (alternate : Bool) (selected : Finset (Fin 6)),
      IsComponentUnion (lockedMate pair alternate) selected →
      ¬ SeedReady (rawSwap lockedWord pair selected) := by
  decide +kernel

/-- Every possible physical linkage fails. No interior state enumeration or
assumption about a preferred current matching is involved. -/
theorem no_ready_phase (pair : TaitColorPair) (mate : Fin 6 → Fin 6)
    (matching : IsActiveMatching lockedTaitWord pair mate)
    (noncrossing : IsNoncrossingMatching mate) (selected : Finset (Fin 6))
    (union : IsComponentUnion mate selected) :
    ¬ Ready (rawSwap lockedWord pair selected) := by
  obtain ⟨alternate,rfl⟩ := locked_matching_exhaustive pair mate matching noncrossing
  exact fun ready => locked_plans_fail pair alternate selected union
    ((seedReady_iff _).mpr ready)

universe u
variable {V I P : Type u} [Fintype V] [Fintype I] [Fintype P]
  [DecidableEq V] [DecidableEq I] [DecidableEq P]

private theorem region_membership_connected (T : PortTangle V I P) (c : Coloring T)
    (pair : TaitColorPair) (selected : I ⊕ P → Prop)
    (region : KempeRegion T c pair selected) {first second : I ⊕ P}
    (connected : KempeConnected T c pair first second) :
    selected first ↔ selected second := by
  induction connected with
  | rel first second step =>
    rcases step.2.2 with vertex | ⟨dart,rfl,rfl⟩
    · exact region.vertex_closed first second step.1 step.2.1 vertex
    · exact (region.alpha_closed dart).symm
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ firstIH secondIH => exact firstIH.trans secondIH

noncomputable section

/-- The selected ports of any saturated current region are closed under the
actual physical mate. Closed components may also belong to the region. -/
theorem region_ports_mate_closed (T : PortTangle V I P) (hcubic : IsCubic T)
    (c : Coloring T) (proper : IsProper c) (pair : TaitColorPair)
    (selected : I ⊕ P → Prop) (region : KempeRegion T c pair selected) (p : P) :
    selected (.inr p) ↔ selected (.inr (physicalMate T hcubic c proper pair p)) := by
  by_cases active : pairActiveDart c pair (.inr p)
  · have mate := (physicalMate_eq_iff_of_active T hcubic c proper pair p _ active).mp rfl
    exact region_membership_connected T c pair selected region mate.2.2
  · rw [physicalMate_eq_self_of_inactive T hcubic c proper pair p active]

/-- One phase may contain any union of current maximal components, including
closed components. Every such phase fails from the locked boundary. -/
theorem no_ready_region (T : PortTangle V I P) (order : Fin 6 ≃ P)
    (hcubic : IsCubic T) (c : Coloring T) (proper : IsProper c)
    (source : orderedWord order c = lockedWord) (pair : TaitColorPair)
    (selected : I ⊕ P → Prop) [DecidablePred selected]
    (region : KempeRegion T c pair selected)
    (noncrossing : IsNoncrossingMatching (orderedPhysicalMate order T hcubic c proper pair)) :
    ¬ Ready (orderedWord order (switchRegion T c pair selected region)) := by
  classical
  let ports : Finset (Fin 6) := Finset.univ.filter fun p => selected (.inr (order p))
  have boundary : orderedProperBoundaryWord order c proper = lockedTaitWord := by
    funext p
    apply Subtype.ext
    exact congrFun source p
  have matching := orderedPhysicalMate_isActiveMatching order T hcubic c proper pair
  rw [boundary] at matching
  have union : IsComponentUnion (orderedPhysicalMate order T hcubic c proper pair) ports := by
    intro p
    simpa [ports,orderedPhysicalMate] using
      region_ports_mate_closed T hcubic c proper pair selected region (order p)
  have changed : orderedWord order (switchRegion T c pair selected region) =
      rawSwap lockedWord pair ports := by
    funext p
    have here := congrFun source p
    change word c (order p) = lockedWord p at here
    simp [orderedWord,word,switchRegion,rawSwap,ports,← here]
  rw [changed]
  exact no_ready_phase pair _ matching noncrossing ports union

/-- Arbitrarily many actual switches confined to closed components. The
colour pair and the current components may change at every step. -/
inductive InteriorHistory (T : PortTangle V I P) : Coloring T → Coloring T → Prop
  | nil (c : Coloring T) : InteriorHistory T c c
  | step {first current : Coloring T} (previous : InteriorHistory T first current)
      (pair : TaitColorPair) (selected : I ⊕ P → Prop) [DecidablePred selected]
      (region : KempeRegion T current pair selected)
      (closed : ∀ p, ¬ selected (.inr p)) :
      InteriorHistory T first (switchRegion T current pair selected region)

omit [Fintype V] [Fintype I] [Fintype P] [DecidableEq V] [DecidableEq I] [DecidableEq P] in
theorem InteriorHistory.physical {T : PortTangle V I P} {first current : Coloring T}
    (history : InteriorHistory T first current) : History T first current := by
  induction history with
  | nil => exact .nil _
  | step previous pair selected region closed ih => exact .step ih pair selected region

omit [Fintype V] [Fintype I] [Fintype P] [DecidableEq V] [DecidableEq I] [DecidableEq P] in
theorem InteriorHistory.word_eq {T : PortTangle V I P} {first current : Coloring T}
    (history : InteriorHistory T first current) : word current = word first := by
  induction history with
  | nil => rfl
  | step previous pair selected region closed ih =>
    funext p
    have here := congrFun ih p
    simpa [word,switchRegion,closed p] using here

/-- An unbounded interior preparation cannot rescue the one-phase
selector. This excludes a mechanism, not arbitrary physical histories. -/
theorem interior_preparation_cannot_finish (T : PortTangle V I P) (order : Fin 6 ≃ P)
    (hcubic : IsCubic T) (first current : Coloring T) (proper : IsProper first)
    (source : orderedWord order first = lockedWord)
    (preparation : InteriorHistory T first current) (pair : TaitColorPair)
    (selected : I ⊕ P → Prop) [DecidablePred selected]
    (region : KempeRegion T current pair selected)
    (noncrossing : IsNoncrossingMatching (orderedPhysicalMate order T hcubic current
      (History.isProper T preparation.physical proper) pair)) :
    ¬ Ready (orderedWord order (switchRegion T current pair selected region)) := by
  have currentWord : orderedWord order current = lockedWord := by
    funext p
    exact (congrFun preparation.word_eq (order p)).trans (congrFun source p)
  exact no_ready_region T order hcubic current
    (History.isProper T preparation.physical proper) currentWord pair selected region noncrossing

end

end Mettapedia.GraphTheory.FourColor.L0BoundaryMotionObstruction
