import MettapediaFourColor.LocalPortTwinSingleton
import MettapediaFourColor.LocalPortTileService

/-!
# Three sixes and no three consecutive fives

The three intervening runs have lengths at most two and sum
to at least four. Up to rotation they are 220, 112, 122 or 222.
We read the two other sixes relative to the six at position zero.
-/
namespace FourColor.Augment.Local.Port.Wheel.Tile
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
set_option maxSynthPendingDepth 10

variable {n : ℕ}

def labels (x y i : Index n) : ℕ := if i = 0 ∨ i = x ∨ i = y then 6 else 5

def Narrow (p : Index n → ℕ) :=
  ∀ i, p i = 5 → p (i - 1) ≠ 5 ∨ p (i + 1) ≠ 5

def Shows (p u : Index n → ℕ) :=
  ∃ j, ∀ i, p (-(i + j)) = u i + 4

def twoPairs : Index 2 → ℕ := ![2,1,1,2,1,1,2]
def oneSingle : Index 3 → ℕ := ![1,2,1,1,2,1,1,2]
def threePairs : Index 4 → ℕ := ![2,1,1,2,1,1,2,1,1]

theorem identify {p : Index n → ℕ} (initial : p 0 = 6)
    (low : ∀ i, p i = 5 ∨ p i = 6) (three : (∑ i, c p i) = 3) :
    ∃ x y, p = labels x y := by
  let S := Finset.univ.filter fun i => p i ≠ 5
  have card : S.card = 3 := by
    simpa only [S,Finset.card_filter,ite_not,c] using three
  have first : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
  have rem : (S.erase 0).card = 2 := by rw [Finset.card_erase_of_mem first,card]
  obtain ⟨x,y,_,eq⟩ := Finset.card_eq_two.mp rem
  refine ⟨x,y,?_⟩
  have all : S = {0,x,y} := by rw [← eq,Finset.insert_erase first]
  funext i
  have read : p i ≠ 5 ↔ i = 0 ∨ i = x ∨ i = y := by
    simpa only [S,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
      Finset.mem_singleton] using (show i ∈ S ↔ i ∈ ({0,x,y} : Finset _) by rw [all])
  unfold labels
  specialize low i
  split
  · rename_i h
    exact low.resolve_left (read.mpr h)
  rename_i h
  exact not_ne_iff.mp (mt read.mp h)

theorem seven {p : Index 2 → ℕ} (initial : p 0 = 6) (low : ∀ i, p i = 5 ∨ p i = 6)
    (three : (∑ i, c p i) = 3) (tight : Narrow p) :
    Shows p twoPairs ∨ Shows p Partition.Rim5656556.shell.width := by
  obtain ⟨x,y,rfl⟩ := identify initial low three
  exact (show ∀ x y : Index 2, Narrow (labels x y) →
    Shows (labels x y) twoPairs ∨ Shows (labels x y) Partition.Rim5656556.shell.width by
      unfold Narrow Shows
      decide +kernel) x y tight

theorem eight {p : Index 3 → ℕ} (initial : p 0 = 6) (low : ∀ i, p i = 5 ∨ p i = 6)
    (three : (∑ i, c p i) = 3) (tight : Narrow p) : Shows p oneSingle := by
  obtain ⟨x,y,rfl⟩ := identify initial low three
  exact (show ∀ x y : Index 3, Narrow (labels x y) → Shows (labels x y) oneSingle by
    unfold Narrow Shows
    decide +kernel) x y tight

theorem nine {p : Index 4 → ℕ} (initial : p 0 = 6) (low : ∀ i, p i = 5 ∨ p i = 6)
    (three : (∑ i, c p i) = 3) (tight : Narrow p) : Shows p threePairs := by
  obtain ⟨x,y,rfl⟩ := identify initial low three
  exact (show ∀ x y : Index 4, Narrow (labels x y) → Shows (labels x y) threePairs by
    unfold Narrow Shows
    decide +kernel) x y tight

def Matched (u : Index n → ℕ) (q : Finset (Index n)) :=
  q.Nonempty ∧ (∀ i ∈ q, i + 1 ∉ q) ∧ ∀ i, u (-i) = if i ∈ q ∨ i - 1 ∈ q then 1 else 2

theorem seven_pairs : Matched twoPairs {2,5} := by
  unfold Matched
  decide +kernel

theorem eight_single : Stem oneSingle := by
  constructor <;> decide +kernel

theorem nine_pairs : Matched threePairs {1,4,7} := by
  unfold Matched
  decide +kernel

end
end FourColor.Augment.Local.Port.Wheel.Tile
