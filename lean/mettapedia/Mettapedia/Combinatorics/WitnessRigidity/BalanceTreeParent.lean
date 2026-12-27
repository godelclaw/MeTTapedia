import Mettapedia.Combinatorics.WitnessRigidity.FairCubeBlocks

/-!
# A minimal family of simultaneous conditional tests via a tree on one cube
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
open Finset JointTest FairCube
open scoped Classical

variable {I : Type*}

noncomputable section

variable [Fintype I] {w : Table I}

abbrev Vertex (I : Type*) := {x : Vec I // x ≠ blank}

omit [Fintype I] in
theorem some_true (x : Vertex I) : ∃ i, x.val i = true := by
  by_contra! h
  exact x.property (funext fun i => by simpa [blank] using h i)

def pick (x : Vertex I) := Classical.choose (some_true x)

omit [Fintype I] in
theorem chosen (x : Vertex I) : x.val (pick x) = true :=
  Classical.choose_spec (some_true x)

def parent (x : Vertex I) := flip (pick x) x.val

theorem down (x : Vertex I) : (active (parent x)).card < (active x.val).card := by
  have he : active (parent x) = (active x.val).erase (pick x) := by
    ext i
    simp only [active,mem_erase,mem_filter,mem_univ,true_and]
    by_cases h : i = pick x
    · simp [h,parent,flip_at,chosen]
    simp [parent,flip_else h,h]
  rw [he]
  exact card_erase_lt_of_mem (by simp [active,chosen])

def Spans (w : Table I) := ∀ x : Vertex I, ∀ y, w x.val y = w (parent x) (flip (pick x) y)

theorem Spans.constant (h : Spans w) (x y : Vec I) :
    w x y = w blank (diff x y) := by
  by_cases hx : x = blank
  · rw [hx,blank_left]
  let a : Vertex I := ⟨x,hx⟩
  have ha := h a y
  have hh := Spans.constant h (parent a) (flip (pick a) y)
  rw [show diff (parent a) (flip (pick a) y) = diff x y from same _ _ _] at hh
  exact ha.trans hh
termination_by (active x).card
decreasing_by exact down a

theorem spans_iff : Spans w ↔ Fair w := by
  refine ⟨fun h => ?_,fun h a y => fair_iff.mp h _ _ _⟩
  apply fair_iff.mpr
  intro i x y
  rw [h.constant x y,h.constant (flip i x) (flip i y),same]

end

end Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
