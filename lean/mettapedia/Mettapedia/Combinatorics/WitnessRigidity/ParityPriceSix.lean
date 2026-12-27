import Mettapedia.Combinatorics.WitnessRigidity.ParityPriceTriple

/-!
# The actual odd and even six-bit words

Turning a single bit pairs the two halves. Turning one further bit
balances each coordinate within a half.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ParityPrice
open Finset MirrorPrice
open scoped Classical

variable {I X : Type*}

noncomputable section

abbrev D := Fin 6
abbrev Word := D → Bool

def parity (x : Word) : Bool := decide ((univ.filter fun i => x i = true).card % 2 = 1)

def change (i : D) (x : Word) (j : D) := if j = i then !(x j) else x j

theorem undo (i : D) (x : Word) : change i (change i x) = x := by
  ext j
  by_cases e : j = i <;> simp [change,e]

theorem parity_change (i : D) (x : Word) : parity (change i x) = !(parity x) := by
  let n (y : Word) (j : D) : ℕ := if y j then 1 else 0
  have g (y : Word) : (∑ j ∈ univ.erase i, n y j) + n y i =
      (univ.filter fun j => y j = true).card := by
    rw [sum_erase_add _ _ (mem_univ i)]
    simp [n]
  have v := g x
  have t := g (change i x)
  have f : ∑ j ∈ univ.erase i, n (change i x) j = ∑ j ∈ univ.erase i, n x j :=
    sum_congr rfl fun j hj => by simp [n,change,(mem_erase.mp hj).1]
  rw [f] at t
  have q : n (change i x) i + n x i = 1 := by cases e : x i <;> simp [n,change,e]
  unfold parity
  apply Bool.eq_iff_iff.mpr
  simp
  omega

def words (b : Bool) := univ.filter fun x => parity x = b

theorem mem_words (b : Bool) (x : Word) : x ∈ words b ↔ parity x = b := by simp [words]

def six : Cube D Word where
  odd := words true
  even := words false
  bit i x := x i
  turn := change
  inv := undo
  diff i x := by simp [change]
  same i j x h := by simp [change,h]
  toEven i x h := (mem_words _ _).mpr (by rw [parity_change,(mem_words _ _).mp h]; rfl)
  toOdd i x h := (mem_words _ _).mpr (by rw [parity_change,(mem_words _ _).mp h]; rfl)

theorem faithful : six.Faithful := fun _ _ h => funext h

theorem cardinal (b : Bool) : (words b).card = 32 := by
  have e : (words true).card = (words false).card :=
    card_bij' (fun x _ => change 0 x) (fun y _ => change 0 y)
      (six.toEven 0) (six.toOdd 0) (fun x _ => undo 0 x) (fun y _ => undo 0 y)
  have f : (words true).card + (words false).card = 64 := by
    have t := card_filter_add_card_filter_not (s := (univ : Finset Word))
      (fun x => parity x = true)
    simpa [words,Word,D,Fintype.card_fun] using t
  cases b <;> omega

theorem half (p : Bool) (i : D) (b : Bool) :
    ((words p).filter fun x => x i = b).card = 16 := by
  let j := i + 1
  have ne : i ≠ j := (show ∀ k : D, k ≠ k+1 by decide) i
  let flip := fun x => change i (change j x)
  have back (x : Word) : parity (flip x) = parity x := by simp [flip,parity_change]
  have other (x : Word) : flip x i = !(x i) := by simp [flip,change,ne]
  have inj : Function.Injective flip :=
    (Function.LeftInverse.injective (g := change i) (undo i)).comp
      (Function.LeftInverse.injective (g := change j) (undo j))
  have g (a : Bool) : ((words p).filter fun x => x i = a).card ≤
      ((words p).filter fun x => x i = !a).card := by
    refine card_le_card_of_injOn flip ?_ inj.injOn
    intro x h
    obtain ⟨u,v⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(mem_words _ _).mpr ((back x).trans ((mem_words _ _).mp u)),
      by rw [other,v]⟩
  have t : ((words p).filter fun x => x i = true).card +
      ((words p).filter fun x => x i = false).card = 32 := by
    simpa [cardinal] using card_filter_add_card_filter_not (s := words p) (fun x => x i = true)
  have m := g false
  have n := g true
  simp only [Bool.not_true,Bool.not_false] at m n
  cases b <;> omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ParityPrice
