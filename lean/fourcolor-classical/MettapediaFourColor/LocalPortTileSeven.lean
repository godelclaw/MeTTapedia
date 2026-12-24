import MettapediaFourColor.LocalPortTileHeat

/-!
# Reading a seven of score seven next to a high vertex

With just one six, both its places must go to unpaid fives.
This separates the six from the high vertex by at least two
fives on both sides. With two sixes at most one fee is available.
One six must touch the high vertex and no three fives occur in
a row. This fixes the other six.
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

variable {p t w : Index 2 → ℕ}

theorem count_seven (u : Index 2 → ℕ) :
    (∑ i, u i) = u 0 + (u 1 + (u 2 + (u 3 + (u 4 + (u 5 + u 6))))) := by
  change (∑ i : Fin 7, u i) = _
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

def SingleSix (p : Index 2 → ℕ) :=
  p 1 = 5 ∧ p 2 = 5 ∧ (p 3 = 5 ∧ p 4 = 6 ∨ p 3 = 6 ∧ p 4 = 5) ∧ p 5 = 5 ∧ p 6 = 5

def DoubleSix (p : Index 2 → ℕ) :=
  (p 1 = 5 ∧ p 2 = 5 ∧ p 3 = 6 ∧ p 4 = 5 ∧ p 5 = 5 ∧ p 6 = 6) ∨
  (p 1 = 6 ∧ p 2 = 5 ∧ p 3 = 5 ∧ p 4 = 6 ∧ p 5 = 5 ∧ p 6 = 5)

variable (b : Cover p t w) (high : 7 ≤ p 0) (cheap : 2 * (∑ i, c p i) + (∑ i, w i) ≤ 7)
include b high cheap

theorem read_seven (reserve : 2 ≤ ∑ i, c p i) : SingleSix p ∨ DoubleSix p := by
  obtain ⟨one,rest⟩ := sole_high b high (by decide) cheap
  have law (i) (ne : i ≠ 0) : p i = 5 + c p i := by
    rcases rest i ne with e|e <;> simp [c,e]
  have e1 := law 1 (by decide)
  have e2 := law 2 (by decide)
  have e3 := law 3 (by decide)
  have e4 := law 4 (by decide)
  have e5 := law 5 (by decide)
  have e6 := law 6 (by decide)
  have e0 : c p 0 = 1 := ite_eq_right (by omega)
  have sum := count_seven (c p)
  have pay1 (h : p 1 = 5) : 1 ≤ w 1 := b.high 1 h (.inl high)
  have pay6 (h : p 6 = 5) : 1 ≤ w 6 := b.high 6 h (.inr high)
  by_cases two : (∑ i, c p i) = 2
  · left
    have exact := exact_help b (by omega)
    have h0 : c p 0 + sixPlace p 6 + sixPlace p 1 + w 0 = 1 := exact 0
    have h1 : c p 1 + sixPlace p 0 + sixPlace p 2 + w 1 = 1 := exact 1
    have h6 : c p 6 + sixPlace p 5 + sixPlace p 0 + w 6 = 1 := exact 6
    have empty (i) (ne : i ≠ 0) (u : sixPlace p i = 0) : p i = 5 := by
      exact (rest i ne).resolve_right (fun h => by simp [sixPlace,h] at u)
    have l := empty 1 (by decide) (by omega)
    have r := empty 6 (by decide) (by omega)
    have u := empty 2 (by decide) (by have := pay1 l; omega)
    have v := empty 5 (by decide) (by have := pay6 r; omega)
    unfold SingleSix
    omega
  right
  have fee : (∑ i, w i) ≤ 1 := by omega
  have side : p 1 ≠ 5 ∨ p 6 ≠ 5 := by
    by_contra! h
    have := pay1 h.1
    have := pay6 h.2
    rw [count_seven] at fee
    omega
  have mid := (no_middle b fee).2.1
  have a : p 2 = 5 → p 1 ≠ 5 ∨ p 3 ≠ 5 := mid 2
  have c₃ : p 3 = 5 → p 2 ≠ 5 ∨ p 4 ≠ 5 := mid 3
  have d : p 4 = 5 → p 3 ≠ 5 ∨ p 5 ≠ 5 := mid 4
  have e : p 5 = 5 → p 4 ≠ 5 ∨ p 6 ≠ 5 := mid 5
  unfold DoubleSix
  omega

end
end FourColor.Augment.Local.Port.Wheel.Tile
