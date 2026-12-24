import MettapediaFourColor.LocalPortTwoRuns

/-!
# An interval with two hexagons on the full rim

A five advances the slot number by one and a six by two.
The tail after a short initial segment consists either entirely
of pairs, or of pairs on both sides of one six. Pin alternating
slots throughout this tail to the hub colour.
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

def start (a b i : ℕ) := i + (if a < i then 1 else 0) + (if b < i then 1 else 0)

def Accept (a b : ℕ) (w : ℕ → Ink) (i : ℕ) (x : Ink) :=
  x ≠ w 0 ∧ ∀ j, start a b i ≤ j → j ≤ start a b (i + 1) → x ≠ w j

def Painted (N a b : ℕ) (w : ℕ → Ink) :=
  ∃ x : ℕ → Ink, x N = x 0 ∧ ∀ t < N, Accept a b w t (x t) ∧ x t ≠ x (t + 1)

def Stripe (w : ℕ → Ink) (m k : ℕ) :=
  ∀ t, m ≤ t → t ≤ k → (t - m) % 2 = 0 → w t = w 0

variable {a b i r s m N : ℕ} {w : ℕ → Ink} {u v : Ink}

theorem stretch (diff : u ≠ v)
    (ord : ∀ t ≤ 2 * r, start a b (i + 1 + t) = m + t)
    (stripe : ∀ t ≤ 2 * r, t % 2 = 0 → w (m + t) = w 0) :
    Link (Accept a b w) i (i + 2 * r + 1) u v := by
  apply pairs r (fun t => w (m + t)) (w 0) stripe diff
  intro t ht x h0 l rgt
  refine ⟨h0,?_⟩
  intro j hj hj'
  rw [show i + t + 1 = i + 1 + t by omega,ord t ht.le] at hj
  rw [show i + t + 1 + 1 = i + 1 + (t + 1) by omega,ord (t + 1) ht] at hj'
  rcases show j = m + t ∨ j = m + (t + 1) by omega with rfl|rfl
  · exact l
  exact rgt

private theorem spare (x y z : Ink) : ∃ t : Ink, t ≠ x ∧ t ≠ y ∧ t ≠ z := by
  revert x y z
  decide +kernel

/-- Petal i ends the initial segment. The other hexagon sits between
r pairs and s pairs. Its middle slot is the only one with a free colour. -/
theorem through_six (first : a ≤ i) (other : b = i + 2 * r + 1)
    (length : N = b + 2 * s + 1) (stripe : Stripe w (i + 2) (N + 2)) (u : Ink) :
    Link (Accept a b w) i N u u := by
  obtain ⟨v,h0,hu,hmid⟩ := spare (w 0) u (w (b + 2))
  have L : Link (Accept a b w) i b u v := by
    rw [other]
    apply stretch (m := i + 2) hu.symm
    · intro t ht
      unfold start
      split_ifs <;> omega
    intro t ht even
    apply stripe <;> omega
  have R : Link (Accept a b w) b N v u := by
    rw [length]
    apply stretch (m := b + 3) hu
    · intro t ht
      unfold start
      split_ifs <;> omega
    intro t ht even
    apply stripe <;> omega
  apply L.join R (by omega) (by omega)
  refine ⟨h0,?_⟩
  intro j lo hi
  have bound : b + 1 ≤ j ∧ j ≤ b + 3 := by
    unfold start at lo hi
    split_ifs at lo hi <;> omega
  by_cases e : j = b + 2
  · exact e.symm ▸ hmid
  rw [stripe j (by omega) (by omega) (by omega)]
  exact h0

theorem through_pairs (length : N = 2 + 2 * r + 1) (stripe : Stripe w 5 (N + 2))
    (diff : u ≠ v) : Link (Accept 0 2 w) 2 N u v := by
  rw [length]
  apply stretch (m := 5) diff
  · intro t ht
    unfold start
    split_ifs <;> omega
  intro t ht even
  apply stripe <;> omega

end
end FourColor.Augment.Local.Port.Wheel.TwoRuns
