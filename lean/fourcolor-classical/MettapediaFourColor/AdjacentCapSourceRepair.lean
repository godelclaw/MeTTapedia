import MettapediaFourColor.KempeCupSplice
import MettapediaFourColor.StripSourceExtension

/-!
# Full-source reconstruction for the two adjacent-cap exits

The retained D0099 caps have three displayed left boundary forms. A side
exit can also traverse either erased cap cup; its two hidden choices are
retained as parameters. A corner exit leaves those cups untouched.

Two explicit core-colouring formulas reconstruct every source edge.
The interface laws identify the exact original edges switched. They do
not yet select the exit from an arbitrary physical exterior, settle the
other twelve source forms, or supply an ambient strict reduction.
-/

namespace FourColor.AdjacentCapSourceRepair

open Color TriangleStripAnchors StripResponseSummary KempeCupSplice
open Mettapedia.GraphTheory.FourColor.Compositional.CyclicBoundaryMatching

def left (l : Fin 3) : Fin 3 → Color :=
  if l = 0 then ![c1,c2,c1] else if l = 1 then ![c0,c1,c2] else ![c0,c2,c1]

def initial (l : Fin 3) : Boundary :=
  ![c2,c3,c0,c3,c2,left l 0,left l 1,left l 2,c3,c1,c3]

def sideBoundary (l : Fin 3) (hiddenLeft hiddenRight : Bool) : Boundary :=
  ![c2,c3,if hiddenRight then c1 else c0,c3,c2,
    if hiddenLeft then c1 + left l 0 else left l 0,left l 1,left l 2,c3,c0,c3]

def sideCore (hiddenRight : Bool) : Fin 8 → Color :=
  ![c0,if hiddenRight then c1 else c2,c0,c3,
    if hiddenRight then c2 else c1,if hiddenRight then c2 else c1,
    if hiddenRight then c1 else c2,c0]

/-- The middle left form has no erased left cup. -/
def LegalSide (l : Fin 3) (hiddenLeft : Bool) : Prop :=
  l = 1 → hiddenLeft = false

instance (l hiddenLeft) : Decidable (LegalSide l hiddenLeft) := by
  unfold LegalSide
  infer_instance

theorem side_valid : ∀ l hiddenLeft hiddenRight,
    LegalSide l hiddenLeft →
      StripSourceExtension.ProperBoundary (sideBoundary l hiddenLeft hiddenRight) ∧
      ValidCore (sideBoundary l hiddenLeft hiddenRight) (sideCore hiddenRight) := by
  intro l hiddenLeft hiddenRight legal
  fin_cases l <;> cases hiddenLeft <;> cases hiddenRight
  all_goals
    first
    | solve | simp [LegalSide] at legal
    | (unfold ValidCore; decide +kernel)

def sideColouring (l : Fin 3) (hiddenLeft hiddenRight : Bool)
    (legal : LegalSide l hiddenLeft) : input0099.graph.Coloring Color :=
  StripSourceExtension.colouring _ _
    (side_valid l hiddenLeft hiddenRight legal).1
    (side_valid l hiddenLeft hiddenRight legal).2

theorem side_outer (l hiddenLeft hiddenRight) (legal : LegalSide l hiddenLeft) (i) :
    sideColouring l hiddenLeft hiddenRight legal (port i) =
      sideBoundary l hiddenLeft hiddenRight i :=
  StripSourceExtension.colour_port _ _ i

def cornerBoundary (l : Fin 3) : Boundary :=
  ![c2,c3,c0,c3,c2,left l 0,left l 1,if l = 1 then c3 else left l 2,c2,c1,c3]

def cornerCore : Fin 8 → Color := ![c0,c1,c0,c3,c3,c1,c2,c0]

theorem corner_valid : ∀ l,
    StripSourceExtension.ProperBoundary (cornerBoundary l) ∧
      ValidCore (cornerBoundary l) cornerCore := by
  unfold ValidCore
  decide +kernel

def cornerColouring (l : Fin 3) : input0099.graph.Coloring Color :=
  StripSourceExtension.colouring _ _ (corner_valid l).1 (corner_valid l).2

theorem corner_outer (l i) : cornerColouring l (port i) = cornerBoundary l i :=
  StripSourceExtension.colour_port _ _ i

def word (l : Fin 3) (i : Fin 11) : Color :=
  initial l i + initial l ⟨(i.val + 1) % 11, by omega⟩

def sideMask (hiddenLeft hiddenRight : Bool) (i : Fin 11) : Bool :=
  decide (i = 8 ∨ i = 9) ||
    (hiddenRight && decide (i = 1 ∨ i = 2)) ||
    (hiddenLeft && decide (i = 4 ∨ i = 5))

def cornerMask (l : Fin 3) (i : Fin 11) : Bool :=
  decide (i = 8 ∨ i = if l = 1 then 6 else 7)

def flip (w : Fin 11 → Color) (mask : Fin 11 → Bool) (i : Fin 11) : Color :=
  if mask i then EdgePerm.e132 (w i) else w i

theorem initial_trace : ∀ l, trace (List.ofFn (initial l)) = List.ofFn (word l) := by
  decide +kernel

theorem side_trace : ∀ l hiddenLeft hiddenRight, LegalSide l hiddenLeft →
    trace (List.ofFn (sideBoundary l hiddenLeft hiddenRight)) =
      List.ofFn (flip (word l) (sideMask hiddenLeft hiddenRight)) := by
  decide +kernel

theorem corner_trace : ∀ l, trace (List.ofFn (cornerBoundary l)) =
    List.ofFn (flip (word l) (cornerMask l)) := by
  decide +kernel

theorem corner_single_trace : ∀ l, trace (List.ofFn (cornerBoundary l)) =
    List.ofFn (KempeIntervalRepair.switch (word l) 8 (if l = 1 then 6 else 7)) := by
  decide +kernel

/-- The original partner map is recovered from the accepted exterior itself. -/
noncomputable def exteriorPartner (l : Fin 3) (w : Chromogram)
    (accepted : matchg [] (List.ofFn (word l)) w) : Fin 11 → Fin 11 :=
  (KempeChromogramMatching.recover_stable (word l) w accepted).choose

theorem exteriorPartner_spec (l : Fin 3) (w : Chromogram)
    (accepted : matchg [] (List.ofFn (word l)) w) :
    Function.Involutive (exteriorPartner l w accepted) ∧
      KempeMatchingChromogram.Noncrossing (exteriorPartner l w accepted) ∧
      (∀ i, exteriorPartner l w accepted i = i ↔ word l i = c1) ∧
      ∀ d : Fin 11 → Color, matchg [] (List.ofFn d) w →
        ∀ i, word l i ≠ c1 →
          matchg [] (List.ofFn (KempeIntervalRepair.switch d i
            (exteriorPartner l w accepted i))) w :=
  (KempeChromogramMatching.recover_stable (word l) w accepted).choose_spec

/-- A guarded corner after any cap history selects one original exterior
component and reconstructs the full source while retaining that exterior. -/
theorem corner_matched_repair {k : ℕ} (l : Fin 3) (w : Chromogram)
    (accepted : matchg [] (List.ofFn (word l)) w)
    (mate : Fin (2 * k) → Fin (2 * k)) (hinv : Function.Involutive mate)
    (hfree : ∀ x, mate x ≠ x)
    (hplanar : IsNoncrossingMatching mate)
    (embed : Fin (2 * k) → Fin 11)
    (reading : ∀ i, embed (mate i) = exteriorPartner l w accepted (embed i))
    (r s : Fin (2 * k)) (hodd : r.val % 2 = 1) (hcorner : s.val = r.val + 1)
    (seed : embed s = 8) (exit : embed r = if l = 1 then 6 else 7)
    (caps : List (Fin (2 * k) × Fin (2 * k)))
    (guards : ∀ cap ∈ caps,
      cap.2.val = cap.1.val + 1 ∧ cap.2.val < r.val ∧ cap.1.val % 2 = 0)
    (branch : closeMany mate caps s = r) :
    matchg [] (trace (List.ofFn (cornerBoundary l))) w ∧
      ∃ colour : input0099.graph.Coloring Color,
        ∀ i, colour (port i) = cornerBoundary l i := by
  have original := corner_seed_history mate hinv hfree hplanar
    (endpoint_parity k mate hinv hfree hplanar) r s hodd hcorner caps guards branch
  have partner : exteriorPartner l w accepted 8 = if l = 1 then 6 else 7 := by
    have h := reading s
    rw [original, seed, exit] at h
    exact h.symm
  have active : word l 8 ≠ c1 := (by decide +kernel : ∀ l, word l 8 ≠ c1) l
  have switched := (exteriorPartner_spec l w accepted).2.2.2 (word l) accepted 8 active
  rw [partner, ← corner_single_trace] at switched
  exact ⟨switched, cornerColouring l, corner_outer l⟩

def middlePorts : Fin 6 → Fin 11 := ![1,2,4,6,8,9]
def outerPorts : Fin 8 → Fin 11 := ![1,2,4,5,6,7,8,9]

/-- The middle source form consumes one erased cup. -/
theorem middle_corner_repair (w : Chromogram)
    (accepted : matchg [] (List.ofFn (word 1)) w)
    (mate : Fin 6 → Fin 6) (hinv : Function.Involutive mate)
    (hfree : ∀ x, mate x ≠ x) (hplanar : IsNoncrossingMatching mate)
    (reading : ∀ i, middlePorts (mate i) = exteriorPartner 1 w accepted (middlePorts i))
    (branch : close mate 0 1 4 = 3) :
    matchg [] (trace (List.ofFn (cornerBoundary 1))) w ∧
      ∃ colour : input0099.graph.Coloring Color,
        ∀ i, colour (port i) = cornerBoundary 1 i := by
  exact corner_matched_repair (k := 3) 1 w accepted mate hinv hfree hplanar
    middlePorts reading 3 4 (by decide) (by decide) (by decide) (by decide)
    [(0,1)] (by decide +kernel) branch

/-- Both outer source forms consume the same two-cup construction. -/
theorem outer_corner_repair (l : Fin 3) (outer : l ≠ 1) (w : Chromogram)
    (accepted : matchg [] (List.ofFn (word l)) w)
    (mate : Fin 8 → Fin 8) (hinv : Function.Involutive mate)
    (hfree : ∀ x, mate x ≠ x) (hplanar : IsNoncrossingMatching mate)
    (reading : ∀ i, outerPorts (mate i) = exteriorPartner l w accepted (outerPorts i))
    (branch : close (close mate 0 1) 2 3 6 = 5) :
    matchg [] (trace (List.ofFn (cornerBoundary l))) w ∧
      ∃ colour : input0099.graph.Coloring Color,
        ∀ i, colour (port i) = cornerBoundary l i := by
  refine corner_matched_repair (k := 4) l w accepted mate hinv hfree hplanar
    outerPorts reading 5 6 (by decide) (by decide) (by decide) ?_
    [(0,1),(2,3)] (by decide +kernel) branch
  simp only [ite_eq_right outer]
  decide

/-- A side repair retains the original-component choices of its active mask.
The displayed cap is supplied with its erased original edge's observation. -/
theorem side_readback {k : ℕ} (mate : Fin (2 * k) → Fin (2 * k))
    (hinv : Function.Involutive mate) (hfree : ∀ x, mate x ≠ x)
    (a b : Fin (2 * k)) (hab : a ≠ b) (embed : Fin (2 * k) → Fin 11)
    (l : Fin 3) (hiddenLeft hiddenRight : Bool) (legal : LegalSide l hiddenLeft)
    (hclosed : Coherent (close mate a b) (fun i => sideMask hiddenLeft hiddenRight (embed i)))
    (hretained : sideMask hiddenLeft hiddenRight (embed a) =
      sideMask hiddenLeft hiddenRight (embed (mate a))) :
    Coherent mate (fun i => sideMask hiddenLeft hiddenRight (embed i)) ∧
      ∃ colour : input0099.graph.Coloring Color,
        ∀ i, colour (port i) = sideBoundary l hiddenLeft hiddenRight i := by
  have readback := (coherent_iff mate hinv hfree a b hab _).mpr ⟨hclosed, hretained⟩
  exact ⟨readback.1, sideColouring l hiddenLeft hiddenRight legal,
    side_outer l hiddenLeft hiddenRight legal⟩

end FourColor.AdjacentCapSourceRepair
