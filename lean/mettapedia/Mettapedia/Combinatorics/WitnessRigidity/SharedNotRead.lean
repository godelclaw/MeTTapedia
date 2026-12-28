import Mettapedia.Combinatorics.WitnessRigidity.SharedNotExact

/-!
# The order retained by observation and by fixed advice
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SharedNot
open Finset InversionBatches
open scoped Classical

variable {X J : Type*}

noncomputable section

variable {I W : Type*} {R : X → W → Prop} {S : Pool X} {k : ℕ}

def OrderReads [Preorder X] (S : Pool X) := Seen S = (· ≤ ·)

def columns [Fintype I] (v : X → I → Bool) : Pool X :=
  univ.image fun i => fun x => v x i

theorem seen_columns [Fintype I] (v : X → I → Bool) : Seen (columns v) = compares v := by
  funext x y
  apply propext
  constructor
  · intro h i
    exact h _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  · intro h p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact h i

def wires [Fintype I] : Pool (Finset I) := columns fun x i => decide (i ∈ x)

theorem wires_read [Fintype I] : OrderReads (wires (I := I)) := by
  unfold OrderReads wires
  rw [seen_columns]
  funext x y
  apply propext
  exact ⟨fun h i hi => of_decide_eq_true (Bool.le_iff_imp.mp (h i) (decide_eq_true hi)),
    fun h i => Bool.le_iff_imp.mpr fun hi => decide_eq_true (h (of_decide_eq_true hi))⟩

def together (S : Pool X) (T : Pool J) : Pool (X × J) :=
  (S.image fun p z => p z.1) ∪ (T.image fun p z => p z.2)

theorem OrderReads.together [Preorder X] [Preorder J] {T : Pool J}
    (hs : OrderReads S) (ht : OrderReads T) :
    OrderReads (SharedNot.together S T) := by
  unfold OrderReads at *
  funext x y
  apply propext
  change _ ↔ x.1 ≤ y.1 ∧ x.2 ≤ y.2
  have hx : Seen S x.1 y.1 = (x.1 ≤ y.1) := congrFun (congrFun hs x.1) y.1
  have hy : Seen T x.2 y.2 = (x.2 ≤ y.2) := congrFun (congrFun ht x.2) y.2
  rw [← hx,← hy]
  simp only [Seen,SharedNot.together,forall_mem_union,forall_mem_image]

theorem fixed_advice (S : Pool X) (U : Pool X)
    (hu : ∀ p ∈ U, ∀ x y, p x = p y) : Seen (S ∪ U) = Seen S := by
  funext x y
  apply propext
  simp only [Seen,forall_mem_union,and_iff_left_iff_imp]
  exact fun _ p hp => (hu p hp x y).le

end

end Mettapedia.Combinatorics.WitnessRigidity.SharedNot
