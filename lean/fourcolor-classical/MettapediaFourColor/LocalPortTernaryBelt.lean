import MettapediaFourColor.LocalPortTernaryMulti

/-!
# Wheel patterns with an arbitrary set of exterior positions
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

namespace Ternary

open Fin.NatCast

namespace Window
variable {n : ℕ}

/-- A zero denotes a vertex of the surviving exterior. Its degree is unrestricted. -/
def keeps (f : Fin (n+5) → ℕ) (i : Fin (n+5)) := decide (f i = 0)

def width (f : Fin (n+5) → ℕ) (i : Fin (n+5)) :=
  if keeps f i then MultiArc.offset (keeps f) i + 1 else f i - 4

def word (f : Fin (n+5) → ℕ) (k : ℕ) : Layout n (k+1) :=
  Row.shell (width f) (k+1)

def Matches (f d : Fin (n+5) → ℕ) :=
  ∀ i, f i = 0 ∨ d i = f i

def Works (f : Fin (n+5) → ℕ) :=
  ∃ k : ℕ, MultiArc.Plan (keeps f) (word f k) ∧ MultiArc.Solves (keeps f) (word f k) ∧
    ∃ i, keeps f i = false ∧ width f i ≤ 2

def test (f : Fin (n+5) → ℕ) (k : ℕ) [NeZero k] (r : ℕ) :=
  check k (sweep k (touching (keeps f) (word f k)) (rounds k r))

theorem works (f : Fin (n+5) → ℕ) (k : ℕ) [NeZero k] (r : ℕ)
    (low : ∀ i, f i = 0 ∨ 5 ≤ f i)
    (len : ∑ i, width f i = k+1)
    (seed : ∃ i, f i = 5 ∨ f i = 6)
    (ok : test f k r = 0) : Works f := by
  refine ⟨k,⟨Row.ordered ⟨?_,len⟩,?_⟩,touching_repair _ _ _ ok,?_⟩
  · intro j
    rcases low j with eq|lt
    · simp [width,keeps,eq]
    simp [width,keeps,show f j ≠ 0 by omega]
    omega
  · intro j h
    change width f j = _
    rw [width,ite_eq_left h]
  obtain ⟨j,h⟩ := seed
  refine ⟨j,?_⟩
  rcases h with h|h <;> simp [width,keeps,h]

end Window
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
