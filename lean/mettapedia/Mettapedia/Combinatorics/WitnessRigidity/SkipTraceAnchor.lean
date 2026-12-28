import Mettapedia.Combinatorics.WitnessRigidity.SkipTraceStar

/-!
# Conditioning preserves the arms of each supported anchor
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipTrace
open Finset CrossMass CrossRead SkipLaw
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {x y z : Bits I} {i j : I} {U F : Finset I}
variable {b : Block I} {d : B → Block I} {a c : B} {w m : Bits I → ℝ} {P : Bits I → Prop}
variable [Fintype B]
variable [Fintype I]
variable {side : I → Bool} {t : Bool} {O : Bits I → Finset I}
variable {h r e : ℕ}

structure StarCase (G : I → I → Prop) (d : B → Block I) (a c : B)
    (side : I → Bool) (t : Bool) (h r e : ℕ) (x : Bits I) : Prop where
  pass : Pass d x
  stars : Stars G d a c side t x h
  ones : hits d a c side t x = r
  zeros : SkipTrace.zeros d a c x = e

structure Test (G : I → I → Prop) (d : B → Block I) (a c : B)
    (side : I → Bool) (t : Bool) (h r e : ℕ) (z : Bits I)
    (m w : Bits I → ℝ) : Prop where
  pins : Pins G (fixedSide G side t (outside d a c) z) z m
  win : ∀ x, w x ≠ 0 → StarCase G d a c side t h r e x
  lower : ∀ x, w x ≤ m x
  pos : ∀ x, 0 ≤ w x

variable (T : Test G d a c side t h r e z m w)

include T in
theorem Test.agree (hx : w x ≠ 0) : Agrees z x (outside d a c z) := by
  have hh := ((T.pos x).lt_of_ne (Ne.symm hx)).trans_le (T.lower x)
  exact fun _ hi => (T.pins.support hh.ne').2 _ (fixed_contains _ _ _ _ _ hi)

include T in
theorem Test.orig (hx : w x ≠ 0) : outside d a c z = outside d a c x :=
  (stable_out _ _ _ _ _ (Test.agree (T := T) hx)).symm

include T in
theorem Test.cell (hg : Correct G d) :
    Cell G d a c (outside d a c z) z w where
  valid := hg
  pos := T.pos
  win _ hx := (T.win _ hx).pass
  frozen _ hx := Test.agree (T := T) hx
  others _ hx := (Test.orig (T := T) hx).symm.subset

include T in
theorem Test.rate_eq (hs : Across G side) (hx : w x ≠ 0)
    (hi : i ∉ outside d a c x) (ht : side i = t) (hcl : Clear G x i) :
    rate (fixedSide G side t (outside d a c) z) z i = 1 / 300 := by
  have hh := ((T.pos x).lt_of_ne (Ne.symm hx)).trans_le (T.lower x)
  have he := fixed_stable hs t (stable_out d a c) z x (T.pins.support hh.ne').2
  rw [← he,rate,ite_eq_right (free_iff.mpr ⟨hi,ht,hcl⟩)]

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipTrace
