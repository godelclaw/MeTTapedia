import MettapediaFourColor.LocalPortTieSpan

/-!
# Reopening the tied end

If the last two nonconsecutive sites agree, thread the prefix
avoiding B and use B on the penultimate petal. Otherwise the
exchange can release the last seam to zero. A repeated pair on
the suffix gives the other two ways to finish.
-/
namespace FourColor.Augment.Local.Port.Wheel.Fan
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
open Fin.NatCast
namespace Tie
local notation "A" => ink 1
local notation "B" => ink 2
local notation "C" => ink 3
variable {n i j : ℕ} {u v h : Ink} {w : ℕ → Ink}

theorem zig (_le : i ≤ j) (start : i % 2 = 0) (last : j % 2 = 0)
    (hu : A ≠ h) (hv : B ≠ h)
    (sites : ∀ t, i ≤ t → t ≤ j → A ≠ w t ∧ B ≠ w t) : Span w h i j A A := by
  let f (t : ℕ) := if t % 2 = 0 then A else B
  refine ⟨f,ite_eq_left start,ite_eq_left last,fun l lo hi => ?_⟩
  have x := sites l lo hi.le
  have y := sites (l + 1) (by omega) hi
  by_cases a : l % 2 = 0
  · rw [show f l = A from ite_eq_left a,show f (l + 1) = B from ite_eq_right (by omega)]
    exact ⟨by decide +kernel,hv,x.2,y.2⟩
  rw [show f l = B from ite_eq_right a,show f (l + 1) = A from ite_eq_left (by omega)]
  exact ⟨by decide +kernel,hu,x.1,y.1⟩

abbrev EvenRow (w : ℕ → Ink) (n : ℕ) := ∀ l ≤ n, l % 2 = 0 → w l = 0
abbrev Side (u : Ink) := u = A ∨ u = C

theorem same (even : n % 2 = 0) (bits : EvenRow w n) (l : Side u) (r : Side v)
    (t : w (n + 1) = v) (x : w (n + 2) = B) : Joins w 0 0 (n + 2) u v := by
  obtain ⟨a,p,ne⟩ := stripeFrom even bits
    ((by decide +kernel : ∀ i, Side i → i ≠ B) u l)
  have f := bits n le_rfl even
  have first := p.next (by omega) ne (by decide +kernel) (by rw [f]; decide +kernel)
    (by rw [t]; exact (by decide +kernel : ∀ i, Side i → B ≠ i) v r)
  obtain ⟨c,bc,c0,cv⟩ := (by decide +kernel :
    ∀ i, ∃ d : Ink, B ≠ d ∧ d ≠ 0 ∧ d ≠ i) v
  exact ⟨c,first.next (by omega) bc c0 (by rw [t]; exact cv)
    (by rw [x]; exact bc.symm),cv⟩

theorem otherHub (even : n % 2 = 0) (sites : ∀ t ≤ n + 1, A ≠ w t ∧ B ≠ w t)
    (live : w (n + 1) ≠ 0) (last : w (n + 2) = B) : Joins w C 0 (n + 2) A A := by
  have p := zig (h := C) (i := 0) (j := n) (w := w) (by omega) rfl even
    (by decide +kernel) (by decide +kernel) (fun l _ m => sites _ (by omega))
  have a := p.next (a := B) (by omega) (by decide +kernel) (by decide +kernel)
    (sites n (by omega)).2 (sites _ le_rfl).2
  exact ⟨0,a.next (by omega) (by decide +kernel) (by decide +kernel)
    live.symm (by rw [last]; decide +kernel),by decide +kernel⟩

/-- Switching the last interval of alternating 0,C leaves C on
the even sites of that interval. Cross its entrance using C,A,
then alternate B,A and finish with B,C. -/
theorem tail (even : n % 2 = 0) (le : j + 1 ≤ n) (odd : j % 2 = 1)
    (bits : ∀ l < j, l % 2 = 0 → w l = 0)
    (head : w j = B) (beginAt : w (j + 1) = C)
    (sites : ∀ l, j < l → l ≤ n + 1 → A ≠ w l ∧ B ≠ w l)
    (finish : w (n + 1) = 0) (x : w (n + 2) = B) : Joins w 0 0 (n + 2) A A := by
  obtain ⟨b,eq⟩ : ∃ t, j = t + 1 := ⟨j-1,by omega⟩
  obtain ⟨a,p,d⟩ := stripeFrom (w := w) (n := b) (by omega)
    (fun l e => bits l (by omega)) (by decide +kernel : A ≠ C)
  have s := p.next (by omega) d (by decide +kernel)
    (by rw [bits b (by omega) (by omega)]; decide +kernel)
    (by rw [← eq,head]; decide +kernel)
  rw [← eq] at s
  have t := s.next (a := A) (by omega) (by decide +kernel) (by decide +kernel)
    (by rw [head]; decide +kernel) (by rw [beginAt]; decide +kernel)
  have r := t.thenSpan (zig (h := 0) (w := w) le (by omega) even
    (by decide +kernel) (by decide +kernel) (fun l lo hi => sites l lo (by omega)))
    (by omega) (by omega)
  have u := r.next (a := B) (by omega) (by decide +kernel) (by decide +kernel)
    (sites _ (by omega) (by omega)).2 (sites _ (by omega) le_rfl).2
  exact ⟨C,u.next (by omega) (by decide +kernel) (by decide +kernel)
    (by rw [finish]; decide +kernel) (by rw [x]; decide +kernel),by decide +kernel⟩

end Tie
end
end FourColor.Augment.Local.Port.Wheel.Fan
