import MettapediaFourColor.StripPinchedRepair
import MettapediaFourColor.AdjacentCapSourceRepair

/-!
# Two caps retaining the same seam colour

The variable cap has ends coloured by the far seam colour and 3. Either
orientation is admitted, and its first vertex retains either 0 or 1 when
proper. If no single original component reaches a proved continuation,
the two anchor components at edges 0 and 3 do so together. The continuation
is the shared pinched-cap law or an existing symbolic source repair.

The exact palette bridge consumes this one argument for both right cap
forms and all three left cap forms. No matching or colouring table is
introduced. These are full-source input repairs; ambient strict reduction
and independent geometric supply remain open.
-/

namespace FourColor.StripCrossCapRepair

open Color TriangleStripAnchors StripResponseSummary StripSourceExtension
open KempeRetainedMatching KempeIntervalRepair

abbrev Terminal := StripSymbolicRepair.Terminal

def boundary (x y z q : Color) : Boundary :=
  ![c0,c1,c0,c2,c3,x,y,z,c2,q,c3]

def Guard (x y z q : Color) : Prop :=
  (x = c0 ∨ x = c1) ∧ (q = c0 ∨ q = c1) ∧ x ≠ y ∧
    ((y = q ∧ z = c3) ∨ (y = c3 ∧ z = q))

instance (x y z q : Color) : Decidable (Guard x y z q) := by
  unfold Guard
  infer_instance

def word (x y z q : Color) (i : Fin 11) : Color :=
  boundary x y z q i + boundary x y z q ⟨(i.val + 1) % 11, by omega⟩

def colour (x y z q : Color) (i : Fin 11) : Color :=
  EdgePerm.e213 (word x y z q i)

theorem word_trace : ∀ x y z q,
    List.ofFn (word x y z q) = trace (List.ofFn (boundary x y z q)) := by
  decide +kernel

theorem input_valid : ∀ x y z q, Guard x y z q →
    ProperBoundary (boundary x y z q) ∧
      (∀ i, colour x y z q i ≠ 0) ∧
      colour x y z q 0 ≠ c1 ∧ colour x y z q 3 ≠ c1 := by
  decide +kernel

/-- Exact normalized recognition of the previously proved pinched-cap input. -/
def Pinched (et : List Color) : Prop :=
  ∃ g : EdgePerm,
    let b := StripSymbolicRepair.readBoundary (et.map g)
    trace (List.ofFn b) = et.map g ∧
      b 0 = c0 ∧ b 1 = c1 ∧ b 2 = c0 ∧ b 3 = c2 ∧ b 4 = c3 ∧
      b 8 = c2 ∧ b 10 = c1 ∧ StripPinchedRepair.Guard (b 5) (b 6) (b 7) (b 9)

instance (et : List Color) : Decidable (Pinched et) := by
  unfold Pinched
  infer_instance

theorem pinched_coclosure {et : List Color} (h : Pinched et) :
    KempeCoclosure Terminal et := by
  obtain ⟨g, trace_eq, h0, h1, h2, h3, h4, h8, h10, guard⟩ := h
  let b := StripSymbolicRepair.readBoundary (et.map g)
  have same : b = StripPinchedRepair.boundary (b 5) (b 6) (b 7) (b 9) := by
    funext i
    fin_cases i <;> simp [b, StripPinchedRepair.boundary, h0, h1, h2, h3, h4, h8, h10]
  apply kempeCoclosure_of_map g
  rw [← trace_eq]
  change KempeCoclosure Terminal (trace (List.ofFn b))
  rw [same]
  exact StripPinchedRepair.boundary_repair _ _ _ _ guard

def Ready (et : List Color) : Prop := StripPinchedRepair.Ready et ∨ Pinched et

instance (et : List Color) : Decidable (Ready et) := by
  unfold Ready
  infer_instance

theorem ready_coclosure {et : List Color} (h : Ready et) : KempeCoclosure Terminal et :=
  h.elim StripPinchedRepair.ready_coclosure pinched_coclosure

def single (x y z q : Color) (i j : Fin 11) : Bool :=
  decide (Ready ((List.ofFn (switch (colour x y z q) i j)).map EdgePerm.e213))

def double (x y z q : Color) (p r : Fin 11) : Bool :=
  decide (Ready ((List.ofFn (switch (switch (colour x y z q) 0 p) 3 r)).map
    EdgePerm.e213))

theorem select : ∀ x y z q, Guard x y z q → ∀ p r,
    double x y z q p r = false →
      KempeIntervalMatching.possible (active (colour x y z q))
        (allowed (single x y z q) 0 p 3 r) 0 11 = false := by
  decide +kernel

/-- Both chosen components belong to the original matching. The next
family consumes the same exterior predicate, retaining genuine witnesses. -/
theorem source_repair (x y z q : Color) (h : Guard x y z q) :
    KempeCoclosure Terminal (List.ofFn (word x y z q)) := by
  apply kempeCoclosure_of_map EdgePerm.e213
  change KempeCoclosure Terminal (List.ofFn (colour x y z q))
  apply two_anchor_coclosure (colour x y z q) (input_valid x y z q h).2.1 0 3
    (input_valid x y z q h).2.2.1 (input_valid x y z q h).2.2.2
    (single x y z q) (double x y z q)
  · intro i j ready
    apply kempeCoclosure_of_map EdgePerm.e213
    exact ready_coclosure (of_decide_eq_true ready)
  · intro p r ready
    apply kempeCoclosure_of_map EdgePerm.e213
    exact ready_coclosure (of_decide_eq_true ready)
  · exact select x y z q h

theorem boundary_repair (x y z q : Color) (h : Guard x y z q) :
    KempeCoclosure Terminal (trace (List.ofFn (boundary x y z q))) := by
  rw [← word_trace]
  exact source_repair x y z q h

/-- False and true select the two related right cap forms. -/
def original (l : Fin 3) (right : Bool) : Boundary :=
  ![if right then c0 else c1,if right then c1 else c0,if right then c0 else c1,
    c3,c2,AdjacentCapSourceRepair.left l 0,AdjacentCapSourceRepair.left l 1,
    AdjacentCapSourceRepair.left l 2,c3,c1,c2]

def palette (right : Bool) : EdgePerm := if right then .e132 else .e123
def leftColour (l : Fin 3) (right : Bool) (i : Fin 3) : Color :=
  palette right ((if right then c0 else c1) + AdjacentCapSourceRepair.left l i)
def seam (right : Bool) : Color := if right then c1 else c0

theorem original_guard : ∀ l right,
    Guard (leftColour l right 0) (leftColour l right 1) (leftColour l right 2)
      (seam right) := by decide +kernel

theorem original_trace : ∀ l right,
    (trace (List.ofFn (original l right))).map (palette right) =
      List.ofFn (word (leftColour l right 0) (leftColour l right 1)
        (leftColour l right 2) (seam right)) := by decide +kernel

/-- All six original cap inputs reuse the same parameterized source law. -/
theorem original_repair (l : Fin 3) (right : Bool) :
    KempeCoclosure Terminal (trace (List.ofFn (original l right))) := by
  apply kempeCoclosure_of_map (palette right)
  rw [original_trace]
  exact source_repair _ _ _ _ (original_guard l right)

end FourColor.StripCrossCapRepair
