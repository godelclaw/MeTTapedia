import MettapediaFourColor.MixedRimStars
import MettapediaFourColor.TwoTipFourIndices

/-!
# One actual paired rim arc has the exact complete attachment relation

The arc may have any number of pairs and may finish across the zero index.
Complete degree-five source stars identify both outer neighbours and the
two endpoint incidences. Every other neighbour is the hub or another
active vertex of the same arc. The exterior relation is exact, with no
assumption about coincidences among the outer labels.
-/
namespace FourColor.PairedArcGeometry

open SimpleGraph Equiv Equiv.Perm PairedFanReconstruction
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap ExceptionalCoreOrientation
open Fin.NatCast Fin.CommRing

def index {n m : ℕ} (start : ℕ) (stop : start + 2 * m + 1 ≤ n + 5)
    (p : Petal m) : Fin (n + 5) :=
  ⟨start + TwoTipFourIndices.offset p + 1,by have := TwoTipFourIndices.offset_lt p; omega⟩

def hatIndex {n m : ℕ} (start : ℕ) (stop : start + 2 * m + 1 ≤ n + 5)
    (i : Fin (m + 1)) : Fin (n + 5) := ⟨start + 2 * i.val,by have := i.isLt; omega⟩

def freeIndex {n m : ℕ} (start : ℕ) (stop : start + 2 * m + 1 ≤ n + 5)
    (i : Fin m) : Fin (n + 5) := ⟨start + 2 * i.val + 1,by have := i.isLt; omega⟩

def initialIndex {n m : ℕ} (start : ℕ) (stop : start + 2 * m + 1 ≤ n + 5) :
    Fin (n + 5) := ⟨start,by omega⟩

def terminalIndex {n m : ℕ} (start : ℕ) (_stop : start + 2 * m + 1 ≤ n + 5) :
    Fin (n + 5) := ⟨(start + 2 * m + 1) % (n + 5),Nat.mod_lt _ (by omega)⟩

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) {n m : ℕ}
  (cyclic : rotation.IsVertexwiseCyclic) (arity : G.degree d.fst = n + 5)
  (tri : Triangular rotation) (start : ℕ) (stop : start + 2 * m + 1 ≤ n + 5)

local notation "R" => PuncturedStarReturns.rim rotation d (n := n)
local notation "B" => MixedRimStars.boundary rotation d cyclic arity tri
local notation "I" => index start stop

def hat (i : Fin (m + 1)) : V := B (hatIndex start stop i)
def free (i : Fin m) : V := B (freeIndex start stop i)
def initial : V := R (initialIndex start stop)
def terminal : V := R (terminalIndex start stop)

private theorem nonzero (p : Petal m) : I p ≠ 0 := by
  intro same
  have value := congrArg Fin.val same
  change start + TwoTipFourIndices.offset p + 1 = 0 at value
  omega

include cyclic arity tri in
private theorem next_edge (i : Fin (n + 5)) : G.Adj (R i) (R (i + 1)) :=
  (Corner.rotate rotation tri (EvenWheelBoundaryReading.hub_corner rotation d cyclic arity i)).1

include cyclic arity tri in
private theorem previous_edge (i : Fin (n + 5)) : G.Adj (R i) (R (i - 1)) := by
  simpa only [sub_add_cancel] using (next_edge rotation d cyclic arity tri (i - 1)).symm

variable (five : ∀ p : Petal m,
  G.degree (PuncturedStarReturns.rim rotation d (index start stop p)) = 5)

include five in
theorem attachments_iff (p : Petal m) (v : V) (away : v ≠ d.fst)
    (outside : ∀ q : Petal m, v ≠ R (I q)) : G.Adj (R (I p)) v ↔
    v ∈ attachments (terminal rotation d start stop) (initial rotation d start stop)
      (hat rotation d cyclic arity tri start stop) (free rotation d cyclic arity tri start stop)
      p := by
  constructor
  · intro edge
    rcases MixedRimStars.five_neighbours rotation d cyclic arity tri (I p) (five p) v edge with
      next | hub | previous | left | right
    · rcases p with ⟨i,b⟩
      cases b
      · have shift : I (i,false) + 1 = I (i,true) := by
          apply Fin.ext
          simp only [index,TwoTipFourIndices.offset,Fin.val_mk,Bool.false_eq_true,
            ite_false,ite_true,Fin.val_add,Fin.val_one]
          rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]
          omega
        exact (outside (i,true) (next.trans (congrArg R shift))).elim
      · by_cases last : i.val + 1 = m
        · have shift : I (i,true) + 1 = terminalIndex start stop := by
            apply Fin.ext
            simp only [index,TwoTipFourIndices.offset,Fin.val_mk,ite_true,Fin.val_add,
              Fin.val_one,terminalIndex]
            congr 1
            omega
          exact Or.inr (Or.inr ⟨last,next.trans (congrArg R shift)⟩)
        · let j : Fin m := ⟨i.val + 1,by have := i.isLt; omega⟩
          have shift : I (i,true) + 1 = I (j,false) := by
            apply Fin.ext
            simp only [index,TwoTipFourIndices.offset,Fin.val_mk,Bool.false_eq_true,
              ite_false,ite_true,Fin.val_add,Fin.val_one,j]
            rw [Nat.mod_eq_of_lt (by have := j.isLt; dsimp [j] at this; omega)]
            omega
          exact (outside (j,false) (next.trans (congrArg R shift))).elim
    · exact (away hub).elim
    · rcases p with ⟨i,b⟩
      cases b
      · by_cases first : i.val = 0
        · have shift : I (i,false) - 1 = initialIndex start stop := by
            apply Fin.ext
            rw [Fin.val_sub_one_of_ne_zero (nonzero start stop _)]
            simp only [index,TwoTipFourIndices.offset,Fin.val_mk,Bool.false_eq_true,
              ite_false,initialIndex]
            omega
          exact Or.inr (Or.inr ⟨first,previous.trans (congrArg R shift)⟩)
        · let j : Fin m := ⟨i.val - 1,by have := i.isLt; omega⟩
          have shift : I (i,false) - 1 = I (j,true) := by
            apply Fin.ext
            rw [Fin.val_sub_one_of_ne_zero (nonzero start stop _)]
            simp only [index,TwoTipFourIndices.offset,Fin.val_mk,Bool.false_eq_true,
              ite_false,ite_true,j]
            omega
          exact (outside (j,true) (previous.trans (congrArg R shift))).elim
      · have shift : I (i,true) - 1 = I (i,false) := by
          apply Fin.ext
          rw [Fin.val_sub_one_of_ne_zero (nonzero start stop _)]
          simp only [index,TwoTipFourIndices.offset,Fin.val_mk,Bool.false_eq_true,
            ite_false,ite_true]
          omega
        exact (outside (i,false) (previous.trans (congrArg R shift))).elim
    · rcases p with ⟨i,b⟩
      cases b
      · apply Or.inl
        have shift : I (i,false) - 1 = hatIndex start stop i.castSucc := by
          apply Fin.ext
          rw [Fin.val_sub_one_of_ne_zero (nonzero start stop _)]
          simp only [index,TwoTipFourIndices.offset,hatIndex,Fin.val_mk,Fin.val_castSucc,
            Bool.false_eq_true,ite_false]
          omega
        exact left.trans (congrArg B shift)
      · apply Or.inr ∘ Or.inl
        have shift : I (i,true) - 1 = freeIndex start stop i := by
          apply Fin.ext
          rw [Fin.val_sub_one_of_ne_zero (nonzero start stop _)]
          simp only [index,TwoTipFourIndices.offset,freeIndex,Fin.val_mk,ite_true]
          omega
        exact left.trans (congrArg B shift)
    · rcases p with ⟨i,b⟩
      cases b
      · apply Or.inr ∘ Or.inl
        exact right
      · apply Or.inl
        have shift : I (i,true) = hatIndex start stop i.succ := by
          apply Fin.ext
          simp only [index,TwoTipFourIndices.offset,hatIndex,Fin.val_mk,Fin.val_succ,ite_true]
          omega
        exact right.trans (congrArg B shift)
  · rcases p with ⟨i,b⟩
    cases b
    · rintro (rfl | rfl | ⟨first,rfl⟩)
      · have shift : I (i,false) - 1 = hatIndex start stop i.castSucc := by
          apply Fin.ext
          rw [Fin.val_sub_one_of_ne_zero (nonzero start stop _)]
          simp only [index,TwoTipFourIndices.offset,hatIndex,Fin.val_mk,Fin.val_castSucc,
            Bool.false_eq_true,ite_false]
          omega
        change G.Adj (R (I (i,false))) (B (hatIndex start stop i.castSucc))
        rw [← shift]
        exact (MixedRimStars.five_corner rotation d cyclic arity tri
          (I (i,false)) (five (i,false))).1
      · exact (MixedRimStars.five_corner rotation d cyclic arity tri
          (I (i,false)) (five (i,false))).2.1
      · have shift : I (i,false) - 1 = initialIndex start stop := by
          apply Fin.ext
          rw [Fin.val_sub_one_of_ne_zero (nonzero start stop _)]
          simp only [index,TwoTipFourIndices.offset,initialIndex,Fin.val_mk,
            Bool.false_eq_true,ite_false]
          omega
        change G.Adj (R (I (i,false))) (R (initialIndex start stop))
        rw [← shift]
        exact previous_edge rotation d cyclic arity tri (I (i,false))
    · rintro (rfl | rfl | ⟨last,rfl⟩)
      · have shift : I (i,true) = hatIndex start stop i.succ := by
          apply Fin.ext
          simp only [index,TwoTipFourIndices.offset,hatIndex,Fin.val_mk,Fin.val_succ,ite_true]
          omega
        exact shift ▸ (MixedRimStars.five_corner rotation d cyclic arity tri
          (I (i,true)) (five (i,true))).2.1
      · have shift : I (i,true) - 1 = freeIndex start stop i := by
          apply Fin.ext
          rw [Fin.val_sub_one_of_ne_zero (nonzero start stop _)]
          simp only [index,TwoTipFourIndices.offset,freeIndex,Fin.val_mk,ite_true]
          omega
        change G.Adj (R (I (i,true))) (B (freeIndex start stop i))
        rw [← shift]
        exact (MixedRimStars.five_corner rotation d cyclic arity tri
          (I (i,true)) (five (i,true))).1
      · have shift : I (i,true) + 1 = terminalIndex start stop := by
          apply Fin.ext
          simp only [index,TwoTipFourIndices.offset,terminalIndex,Fin.val_mk,ite_true,
            Fin.val_add,Fin.val_one]
          congr 1
          omega
        change G.Adj (R (I (i,true))) (R (terminalIndex start stop))
        rw [← shift]
        exact next_edge rotation d cyclic arity tri (I (i,true))

end
end FourColor.PairedArcGeometry
