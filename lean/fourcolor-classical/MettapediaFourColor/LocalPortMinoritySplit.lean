import MettapediaFourColor.LocalPortMinorityChain

/-!
# Allocate the ordinary measurements to neighbouring ties

A demand a(i) may go left to b(i−1) or right to b(i). Send right
the largest uncovered demand in a suffix ending here, truncated
below at zero. Four terms suffice by the cycle inequality.
-/
namespace FourColor.Augment.Local.Port.Dual.Minority
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Fifths
open Board

def overflow (a b : Id → ℤ) (i : Id) :=
  max 0 (a i - b (i+4) +
    max 0 (a (i+4) - b (i+3) +
    max 0 (a (i+3) - b (i+2) +
    max 0 (a (i+2) - b (i+1)))))

structure Split (a b : Id → ℤ) where
  l : Id → ℤ
  r : Id → ℤ
  s : Id → ℤ
  left : ∀ i, 0 ≤ l i
  right : ∀ i, 0 ≤ r i
  spare : ∀ i, 0 ≤ s i
  demand : ∀ i, a i = l i + r i
  account : ∀ i, b i = r i + l (i+1) + s i

variable {a b : Id → ℤ}

private theorem sums (i : Id) :
    i+1+1 = i+2 ∧ i+1+2 = i+3 ∧ i+1+3 = i+4 ∧ i+1+4 = i ∧
    i+2+1 = i+3 ∧ i+2+2 = i+4 ∧ i+3+1 = i+4 := by decide +revert +kernel

theorem Enough.upper (h : Enough a b) (i : Id) : overflow a b i ≤ a i := by
  obtain ⟨p,q,r,_,u,v,t⟩ := sums i
  have two := h.two (i+3)
  have three := h.three (i+2)
  have four := h.four (i+1)
  rw [t] at two
  rw [u,v] at three
  rw [p,q,r] at four
  have aa := h.first i
  have bb := h.second (i+4)
  unfold overflow
  omega

theorem Enough.next (h : Enough a b) (i : Id) :
    overflow a b i + a (i+1) - overflow a b (i+1) ≤ b i := by
  obtain ⟨p,q,r,s,_⟩ := sums i
  have cap := h.cycle i
  unfold overflow
  rw [p,q,r,s]
  omega

def Enough.plan (h : Enough a b) : Split a b where
  l i := a i - overflow a b i
  r := overflow a b
  s i := b i - (overflow a b i + (a (i+1) - overflow a b (i+1)))
  left i := sub_nonneg.mpr (h.upper i)
  right _ := le_max_left _ _
  spare i := by have hi := h.next i; omega
  demand _ := by omega
  account _ := by omega

end Fifths

end
end FourColor.Augment.Local.Port.Dual.Minority
