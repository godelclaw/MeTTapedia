import Mettapedia.Combinatorics.WitnessRigidity.LexChainsCapacity
import Mettapedia.Combinatorics.WitnessRigidity.InversionBatchesAlphabet

/-!
# A finite union of chains in any partially ordered alphabet

There need be no ambient finite rank system. Sorting each class by
its principal ideal in the chosen set of outputs gives a phase code.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LexChains
open Finset
open scoped Classical

variable {X Y A B : Type*} {I J : Type} {g : ℕ}

open InversionBatches

variable [PartialOrder X] {D : Finset X}

def Packing (D : Finset X) (g : ℕ) :=
  ∃ p : X → ℕ, (∀ x ∈ D, p x < g) ∧
    ∀ x ∈ D, ∀ y ∈ D, p x = p y → x ≤ y ∨ y ≤ x

/-- On comparable inputs with the same label, the outputs are ordered.
There is no requirement on the order of the labels themselves. -/
def Labelled (R : Y → Y → Prop) (q : Y → X) (g : ℕ) :=
  ∃ p : Y → ℕ, (∀ y, p y < g) ∧ ∀ ⦃y z⦄, R y z → p y = p z → q y ≤ q z

theorem Labelled.packing [DecidableEq X] {q : Y → X} {R : Y → Y → Prop}
    (h : Labelled R q g) {s : Finset Y} (cmp : Comparable R s) :
    Packing (s.image q) g := by
  obtain ⟨p,small,mono⟩ := h
  have pick : ∀ x ∈ s.image q, ∃ y ∈ s, q y = x := fun _ hx => mem_image.mp hx
  let a := fun x => if hx : x ∈ s.image q then p (pick x hx).choose else 0
  refine ⟨a, fun x hx => ?_, fun x hx x' hx' eq => ?_⟩
  · simp only [a, dite_eq_left hx]
    exact small _
  simp only [a, dite_eq_left hx, dite_eq_left hx'] at eq
  obtain ⟨m,f⟩ := (pick x hx).choose_spec
  obtain ⟨m',f'⟩ := (pick x' hx').choose_spec
  rw [← f, ← f']
  exact (cmp _ m _ m').imp (fun le => mono le eq) (fun le => mono le eq.symm)

noncomputable def idealSize (D : Finset X) (x : X) := (D.filter (· ≤ x)).card

theorem idealSize_strict {x y : X} (hy : y ∈ D) (lt : x < y) :
    idealSize D x < idealSize D y := by
  apply card_lt_card
  refine ⟨fun z m => mem_filter.mpr ⟨(mem_filter.mp m).1, (mem_filter.mp m).2.trans lt.le⟩, ?_⟩
  exact fun sub => lt.not_ge (mem_filter.mp (sub (mem_filter.mpr ⟨hy, le_rfl⟩))).2

theorem Packing.code (h : Packing D g) :
    ∃ c : Fin D.card → X, Function.Injective c ∧ Phases (· ≤ ·) c g ∧
      ∀ i, c i ∈ D := by
  obtain ⟨phase, small, cmp⟩ := h
  let key := fun x => toLex (phase x, idealSize D x)
  have both {x y : X} (hx : x ∈ D) (hy : y ∈ D) (le : key x ≤ key y) :
      phase x ≤ phase y ∧ (phase x = phase y → x ≤ y) := by
    rcases Prod.Lex.toLex_le_toLex.mp le with lt | ⟨eq,inc⟩
    · exact ⟨lt.le, fun same => False.elim (lt.ne same)⟩
    refine ⟨eq.le, fun e => ?_⟩
    rcases cmp x hx y hy e with xy | yx
    · exact xy
    by_contra no
    exact (idealSize_strict hx (lt_of_le_of_ne yx (fun e => no e.ge))).not_ge inc
  have inj : Set.InjOn key D := by
    intro x hx y hy e
    have eq := le_antisymm (both hx hy e.le).1 (both hy hx e.ge).1
    exact le_antisymm ((both hx hy e.le).2 eq) ((both hy hx e.ge).2 eq.symm)
  let ord := (D.image key).orderEmbOfFin (card_image_of_injOn inj)
  have exists_point : ∀ i, ∃ x ∈ D, key x = ord i :=
    fun i => mem_image.mp (orderEmbOfFin_mem _ _ i)
  choose c mem index using exists_point
  refine ⟨c, fun i j e => ord.injective (by rw [← index, ← index, e]),
    ⟨fun i => phase (c i), fun i => small _ (mem i), fun i j hij => ?_⟩, mem⟩
  exact both (mem i) (mem j) (by rw [index, index]; exact ord.monotone hij)

end Mettapedia.Combinatorics.WitnessRigidity.LexChains
