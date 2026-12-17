import Mettapedia.Combinatorics.WitnessRigidity.LiftFour

/-!
# A rank bound from one-site and two-site tests

A nonzero diagonal value can be proportional to the row direction in
only two ways. The two classes have no interaction. Within a class, a
triangle with nonconstant edge labels would cancel a diagonal value.
This makes the off-diagonal entries constant in each class.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Lift

variable {I Y : Type*} [AddCommGroup Y] [Module F Y]

structure Tests (I Y : Type*) [AddCommGroup Y] [Module F Y] where
  diag : I → Y
  dir : I → Y
  label : I → I → F
  sym : ∀ i j, label i j = label j i
  nz : ∀ i, diag i ≠ 0
  edge : ∀ i j, i ≠ j → diag i ≠ label i j • dir i
  face : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    diag i ≠ (label i j + label i k - label j k) • dir i

namespace Tests

variable (T : Tests I Y) {i j k : I} {a b : F}

def marked (a : F) (i : I) := T.diag i = a • T.dir i

theorem nonzero (h : T.marked a i) : a ≠ 0 := by
  rintro rfl
  exact T.nz i (by simpa [marked] using h)

theorem unique (h : T.marked a i) (g : T.marked b i) : a = b := by
  have t : T.dir i ≠ 0 := fun u => T.nz i (by simpa [marked,u] using h)
  exact (smul_left_injective F t) (h.symm.trans g)

theorem miss (h : T.marked a i) (ne : i ≠ j) : T.label i j ≠ a := by
  intro e
  exact T.edge i j ne (e.symm ▸ h : T.diag i = T.label i j • T.dir i)

theorem across (h : T.marked a i) (g : T.marked b j) (ne : a ≠ b) : T.label i j = 0 := by
  have diff : i ≠ j := by rintro rfl; exact ne (T.unique h g)
  have f := T.miss g diff.symm
  rw [T.sym] at f
  exact (show ∀ x y z : F, x ≠ 0 → y ≠ 0 → x ≠ y → z ≠ x → z ≠ y → z = 0 by decide)
    _ _ _ (T.nonzero h) (T.nonzero g) ne (T.miss h diff) f

theorem no_triangle (h : T.marked a i) (e : i ≠ j) (g : i ≠ k) (p : j ≠ k) :
    T.label i j + T.label i k - T.label j k ≠ a := by
  intro u
  exact T.face i j k e g p (by rw [u]; exact h)

set_option synthInstance.maxSize 256 in
theorem triangle (h : T.marked a i) (g : T.marked a j) (p : T.marked a k)
    (ij : i ≠ j) (ik : i ≠ k) : T.label i j = T.label i k := by
  by_cases jk : j = k
  · rw [jk]
  have x := T.no_triangle g ij.symm jk ik
  have y := T.no_triangle p ik.symm (Ne.symm jk) ij
  rw [T.sym j i] at x
  rw [T.sym k i,T.sym k j] at y
  exact (show ∀ a x y z : F, x ≠ a → y ≠ a → z ≠ a →
      x + z - y ≠ a → y + z - x ≠ a → x = y by decide)
    _ _ _ _ (T.miss h ij) (T.miss h ik) (T.miss g jk) x y

theorem uniform (a : F) : ∃ t : F, ∀ i, T.marked a i → t ≠ a ∧
    ∀ j, T.marked a j → i ≠ j → T.label i j = t := by
  by_cases e : ∃ i j, T.marked a i ∧ T.marked a j ∧ i ≠ j
  · obtain ⟨i,j,h,g,ne⟩ := e
    refine ⟨T.label i j,fun k p => ⟨T.miss h ne,fun l r kl => ?_⟩⟩
    by_cases ki : k = i
    · subst k
      exact T.triangle h r g kl ne
    rw [T.triangle p r h kl ki,T.sym k i]
    exact T.triangle h p g (Ne.symm ki) ne
  exact ⟨0,fun i h => ⟨(T.nonzero h).symm,fun j g d => (e ⟨i,j,h,g,d⟩).elim⟩⟩

end Tests
end Mettapedia.Combinatorics.WitnessRigidity.Lift
