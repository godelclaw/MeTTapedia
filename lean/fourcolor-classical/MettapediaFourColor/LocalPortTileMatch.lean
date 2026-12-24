import MettapediaFourColor.LocalPortTileRim

/-!
# Reading a matching from an exact tiling

Pair consecutive fives except across a marked edge. A five
covered once has exactly one such partner. No search is needed.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

namespace Tile
variable {n : ℕ} {p t w : Index n → ℕ}

def pairs (p t : Index n → ℕ) : Finset (Index n) :=
  Finset.univ.filter (fun i => p i = 5 ∧ p (i+1) = 5 ∧ t i = 0)

theorem mem (i : Index n) : i ∈ pairs p t ↔ p i = 5 ∧ p (i+1) = 5 ∧ t i = 0 := by
  simp [pairs]

variable {m : ℕ} (b : Tiling p t w) (big : Tight p w m)
include b in
theorem disjoint (i : Index n) (a : i ∈ pairs p t) : i+1 ∉ pairs p t := by
  obtain ⟨x,y,z⟩ := mem i |>.mp a
  intro h
  obtain ⟨_,u,v⟩ := mem _ |>.mp h
  have hit := b.all (i+1)
  simp [mult,c,x,y,z,u,v] at hit

include b big
theorem matched (once : ∀ i, mult p t i < 2) (i : Index n) :
    p i = if i ∈ pairs p t ∨ i-1 ∈ pairs p t then 5 else 6 := by
  simp only [mem,sub_add_cancel]
  by_cases x : p i = 5
  · have a : (p (i+1) = 5 ∧ t i = 0) ∨ (p (i-1) = 5 ∧ t (i-1) = 0) := by
      specialize once i
      unfold mult at once
      by_cases r : p (i+1) = 5 <;> by_cases l : p (i-1) = 5 <;>
        simp only [c,x,r,l,↓reduceIte] at once <;>
        simp only [r,l,true_and,false_and,false_or,or_false] <;> omega
    rw [x]
    split
    · rfl
    rename_i h
    exact False.elim (h (a.imp (fun g => ⟨rfl,g⟩) (fun g => ⟨g.1,rfl,g.2⟩)))
  simp [six b big i x]

theorem used (once : ∀ i, mult p t i < 2) : (pairs p t).Nonempty := by
  by_contra h
  have empty := Finset.not_nonempty_iff_eq_empty.mp h
  have all (i : Index n) : c p i = 1 := by
    have d := matched b big once i
    simp [empty] at d
    simp [c,d]
  have sum : (∑ i, c p i) = n+5 := by simp [all,Index]
  have := (tight b big).1
  have := big.long
  omega

end Tile
end
end FourColor.Augment.Local.Port.Wheel
