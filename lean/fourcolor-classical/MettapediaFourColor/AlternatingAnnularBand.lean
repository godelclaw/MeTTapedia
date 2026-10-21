import FourColor.Color
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

/-!
# Complete colourings of annular bands with two collapsed caps

An even-width triangular annulus has arbitrarily many cyclic rows. At
each end a pole meets the whole endpoint row, and independent free ports
meet the pole and their two consecutive row vertices. These are the
geometric boundary shapes left by the wheel and coupled-rim contractions.

One bit alternates around each row, the other between rows. Each pole
and its free ports use the complementary pair of colours. This constructs
one whole field for every width and length, without a table or a Four
Colour theorem. It does not assert extension of arbitrary prescribed
boundary fields or prove an embedding for an arbitrary supplied graph.
-/

namespace FourColor.AlternatingAnnularBand

open SimpleGraph Color

def width (r : ℕ) := 2 * (r + 1)

abbrev Column (r : ℕ) := Fin (width r)
abbrev Row (n : ℕ) := Fin (n + 1)
abbrev Vertex (n r : ℕ) := Bool ⊕ ((Bool × Fin (r + 1)) ⊕ (Row n × Column r))

instance (r : ℕ) : NeZero (width r) := ⟨by unfold width; omega⟩

def pairedColumn {r : ℕ} (j : Fin (r + 1)) : Column r := ⟨2 * j.val,by unfold width; omega⟩

def onEnd {n : ℕ} (side : Bool) (i : Row n) : Prop :=
  i.val = if side then n else 0

def rel (n r : ℕ) : Vertex n r → Vertex n r → Prop
  | .inl side, .inr (.inl (other,_)) => side = other
  | .inl side, .inr (.inr (i,_)) => onEnd side i
  | .inr (.inl (side,j)), .inr (.inr (i,c)) =>
    onEnd side i ∧ (c = pairedColumn j ∨ c = pairedColumn j + 1)
  | .inr (.inr (i,c)), .inr (.inr (j,d)) =>
    (i = j ∧ (cycleGraph (width r)).Adj c d) ∨
      (i.val + 1 = j.val ∧ (c = d ∨ c = d + 1))
  | _, _ => False

def graph (n r : ℕ) : SimpleGraph (Vertex n r) := SimpleGraph.fromRel (rel n r)

instance (n r : ℕ) : DecidableRel (rel n r) := by
  rintro (a | (⟨b,j⟩ | ⟨i,c⟩)) (d | (⟨e,k⟩ | ⟨j,f⟩)) <;>
    dsimp only [rel,onEnd] <;> infer_instance

instance (n r : ℕ) : DecidableRel (graph n r).Adj := by
  unfold graph
  infer_instance

noncomputable section

private def columnColour (r : ℕ) : (cycleGraph (width r)).Coloring Bool :=
  cycleGraph.bicoloring_of_even (width r) ⟨r + 1,by unfold width; omega⟩

def rowPhase {n : ℕ} (i : Row n) : Bool := decide (i.val % 2 = 1)

def endPhase (n : ℕ) (side : Bool) : Bool := if side then decide (n % 2 = 1) else false

private theorem row_ne {n : ℕ} (i j : Row n) (step : i.val + 1 = j.val) :
    rowPhase i ≠ rowPhase j := by
  by_cases a : i.val % 2 = 1 <;> by_cases b : j.val % 2 = 1 <;>
    simp_all [rowPhase] <;> omega

private theorem at_end {n : ℕ} (side : Bool) (i : Row n) (endpoint : onEnd side i) :
    rowPhase i = endPhase n side := by
  cases side <;> simp_all [onEnd,rowPhase,endPhase]

private theorem high_ne : ∀ a b x y : Bool, a ≠ b →
    Color.ofBits a x ≠ Color.ofBits b y := by decide +kernel

private theorem low_ne : ∀ a x y : Bool, x ≠ y →
    Color.ofBits a x ≠ Color.ofBits a y := by decide +kernel

def value (n r : ℕ) : Vertex n r → Color
  | .inl side => Color.ofBits (!(endPhase n side)) false
  | .inr (.inl (side,_)) => Color.ofBits (!(endPhase n side)) true
  | .inr (.inr (i,c)) => Color.ofBits (rowPhase i) (columnColour r c)

private theorem rel_proper (n r : ℕ) {u v : Vertex n r} (edge : rel n r u v) :
    value n r u ≠ value n r v := by
  rcases u with side | (⟨side,k⟩ | ⟨i,c⟩)
  · rcases v with other | (⟨other,j⟩ | ⟨j,d⟩)
    · exact edge.elim
    · change side = other at edge
      subst other
      exact low_ne _ false true (by decide)
    · have endpoint : rowPhase j = endPhase n side := at_end side j edge
      change Color.ofBits (!(endPhase n side)) false ≠
        Color.ofBits (rowPhase j) (columnColour r d)
      rw [endpoint]
      exact high_ne _ _ _ _ (Bool.not_ne_self _)
  · rcases v with other | (⟨other,j⟩ | ⟨j,d⟩)
    · exact edge.elim
    · exact edge.elim
    · have endpoint : rowPhase j = endPhase n side := at_end side j edge.1
      change Color.ofBits (!(endPhase n side)) true ≠
        Color.ofBits (rowPhase j) (columnColour r d)
      rw [endpoint]
      exact high_ne _ _ _ _ (Bool.not_ne_self _)
  · rcases v with other | (⟨other,j⟩ | ⟨j,d⟩)
    · exact edge.elim
    · exact edge.elim
    · rcases edge with ⟨same,around⟩ | ⟨next,_⟩
      · subst j
        exact low_ne _ _ _ ((columnColour r).valid around)
      · exact high_ne _ _ _ _ (row_ne i j next)

/-- A complete compatible field, uniform in both width and row count. -/
def colouring (n r : ℕ) : (graph n r).Coloring Color :=
  .mk (value n r) (by
    intro u v edge
    rcases edge with ⟨_,forward | backward⟩
    · exact rel_proper n r forward
    · exact (rel_proper n r backward).symm)

/-- Retain the old vertices when adding two rows at the far end. The
endpoint attachments change, so this is not asserted to be a graph hom. -/
def includeTwo {n r : ℕ} : Vertex n r → Vertex (n + 2) r
  | .inl side => .inl side
  | .inr (.inl port) => .inr (.inl port)
  | .inr (.inr (i,c)) => .inr (.inr (i.castAdd 2,c))

theorem includeTwo_injective (n r : ℕ) :
    Function.Injective (includeTwo (n := n) (r := r)) := by
  rintro (a | (⟨b,j⟩ | ⟨i,c⟩)) (d | (⟨e,k⟩ | ⟨j,f⟩)) same <;>
    simp_all [includeTwo,Fin.ext_iff]

/-- The constructive complete field extends by two rows while retaining
all old vertex colours, including both full endpoint observations.
This is a law for the explicitly constructed joint field, not for every
arbitrary colouring or independently chosen endpoint marginals. -/
theorem colouring_add_two (n r : ℕ) (v : Vertex n r) :
    colouring (n + 2) r (includeTwo v) = colouring n r v := by
  rcases v with side | (⟨side,j⟩ | ⟨i,c⟩)
  · change value (n + 2) r (includeTwo (.inl side)) = value n r (.inl side)
    simp [value,includeTwo,endPhase,Nat.add_mod]
  · change value (n + 2) r (includeTwo (.inr (.inl (side,j)))) =
      value n r (.inr (.inl (side,j)))
    simp [value,includeTwo,endPhase,Nat.add_mod]
  · rfl

theorem vertex_count (n r : ℕ) :
    Fintype.card (Vertex n r) = 2 + (n + 2) * (2 * (r + 1)) := by
  simp only [Vertex,width,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  ring

/-- Width and length are actual graph-size parameters, not a finite list
of separately supplied base colourings. -/
theorem unbounded (r bound : ℕ) : ∃ n, bound < Fintype.card (Vertex n r) := by
  refine ⟨bound,?_⟩
  rw [vertex_count]
  nlinarith

end
end FourColor.AlternatingAnnularBand
