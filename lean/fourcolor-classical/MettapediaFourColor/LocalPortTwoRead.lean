import MettapediaFourColor.LocalPortTwoHeads
import MettapediaFourColor.LocalPortRow
import MettapediaFourColor.LocalPortPartition

/-!
# Reading the two runs on an ordered wheel

The two hexagons are at a and b. Every other petal advances
by one. A word pins alternating tail slots to slot zero and
the two inner slots of the head to one another.
-/
namespace FourColor.Augment.Local.Port.Wheel.TwoRuns
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
set_option maxSynthPendingDepth 10

variable {n a b : ℕ}

def width (a b : ℕ) (i : Index n) : ℕ := if i.val = a ∨ i.val = b then 2 else 1

def shell (n a b : ℕ) := Row.shell (n := n) (width a b) (n + 7)

theorem Shape.range {N : ℕ} (h : Shape N a b) :
    a < b ∧ b < N ∧ (a = 1 ∨ a = 3 ∨ a = 0) ∧
    4 ≤ offset a ∧ offset a ≤ 5 ∧ (N + 2 - offset a) % 2 = 0 := by
  cases h <;> norm_num [offset] <;> omega

variable (h : Shape (n + 5) a b)
include h

theorem advance (i : Index n) :
    start a b (i.val + 1) = start a b i.val + width a b i := by
  have bound := h.range
  unfold start width
  split_ifs <;> omega

theorem count (t : ℕ) (ht : t ≤ n + 5) :
    Row.count (n := n) (width a b) t = start a b t := by
  induction t with
  | zero => rw [Row.first]; simp [start]
  | succ t ih =>
    let i : Index n := ⟨t,ht⟩
    rw [Row.next (width a b) i,ih (by omega)]
    exact (advance h i).symm

theorem end_slot : start a b (n + 5) = n + 7 := by
  have bound := h.range
  unfold start
  split_ifs <;> omega

theorem fits : Row.Fits (n := n) (width a b) (n + 7) := by
  refine ⟨fun i => by unfold width; split <;> decide,?_⟩
  have e := count h (n + 5) le_rfl
  have all : Finset.univ.filter (fun i : Index n => i.val < n + 5) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => i.isLt
  rw [Row.count,all,end_slot h] at e
  exact e

theorem slot (i : Index n) (t : ℕ) :
    (shell n a b).slot i t = ((start a b i.val + t : ℕ) : Fin (n + 7)) := by
  rw [shell,Row.slot,count h _ i.isLt.le]

theorem joins (i : Index n) (j : ℕ) (lo : start a b i.val ≤ j)
    (hi : j ≤ start a b (i.val + 1)) :
    (shell n a b).Joined i (j : Fin (n + 7)) := by
  rw [advance h] at hi
  refine ⟨⟨j - start a b i.val,show j - start a b i.val < width a b i + 1 by omega⟩,?_⟩
  rw [slot h]
  exact congrArg Nat.cast (Nat.add_sub_of_le lo)

theorem ready {w : Word (n + 7)}
    (done : Painted (n + 5) a b (fun t => w (t : Fin (n + 7)))) :
    (shell n a b).Ready w := by
  obtain ⟨f,wrap,ok⟩ := done
  refine ⟨w ((0 : ℕ) : Fin (n + 7)),fun i => f i.val,?_⟩
  intro i
  obtain ⟨⟨hub,clear⟩,ne⟩ := ok i.val i.isLt
  refine ⟨hub,?_,?_⟩
  · change f i.val ≠ f (i + 1).val
    rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod]
    by_cases e : i.val + 1 < n + 5
    · rwa [Nat.mod_eq_of_lt e]
    rw [show i.val + 1 = n + 5 by omega,Nat.mod_self,← wrap]
    rwa [show i.val + 1 = n + 5 by omega] at ne
  intro t
  rw [slot h]
  apply clear
  · omega
  rw [advance h]
  exact Nat.add_le_add_left (show t.val ≤ width a b i from Nat.le_of_lt_succ t.isLt) _

end
end FourColor.Augment.Local.Port.Wheel.TwoRuns
