import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorBox

/-!
# Single-incidence masks with enough space at every rank threshold
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {h e v : ℕ}

variable {D E : Finset (Fin r)} {x y : Mask r l}


def allowed (D : Finset (Fin r)) (b l e : ℕ) : Finset (Mask r l) :=
  if D.card = 1 then box D l ((e+1)^2) \ box D l (e^2)
  else if D.card = 2 then box D l (e^2) \ box D l (marks b e)
  else if D.card = 3 then box D l (marks b e)
  else ∅

def quota (b h e : ℕ) := if h = 1 then 2*e+1 else demand b h e

theorem allowed_count (D : Finset (Fin r)) (hb : b = 6*p)
    (hl : b^2 < l) (he : e < b) (hd : 1 ≤ D.card) (hu : D.card ≤ 3) :
    l^r*(b^(2*(D.card-1))*quota b D.card e) ≤ (allowed D b l e).card*l^D.card := by
  have he' : (e+1)^2 < l := lt_of_le_of_lt (Nat.pow_le_pow_left he 2) hl
  have ht : e^2 < l := lt_of_le_of_lt (Nat.pow_le_pow_left he.le 2) hl
  have hm := marks_le b e
  have hs : D.card = 1 ∨ D.card = 2 ∨ D.card = 3 := by omega
  rcases hs with h|h|h
  · have hh := layer_count (s := e^2) D he' (Nat.pow_le_pow_left (Nat.le_succ e) 2)
    simp [allowed,quota,h] at hh ⊢
    linarith
  · have hh := layer_count D ht hm
    simp [allowed,quota,h] at hh ⊢
    linarith [Nat.mul_le_mul_left (l^r) (pair_square hb he.le)]
  have hh := box_count D (hm.trans_lt ht)
  simp [allowed,quota,h] at hh ⊢
  linarith [Nat.mul_le_mul_left (l^r) (triple_cube hb e)]

def Slots (b r l t w : ℕ) :=
  ∀ h : ℕ, 1 ≤ h → h ≤ 3 → w*l^h ≤ t*l^r*b^(2*(h-1))

theorem available (D : Finset (Fin r)) (hb : b = 6*p)
    (hl : b^2 < l) (he : e < b) (hd : 1 ≤ D.card) (hu : D.card ≤ 3)
    (hs : Slots b r l t w) :
    w*quota b D.card e ≤ (allowed D b l e).card*t := by
  have hp : 0 < l := by omega
  apply le_of_mul_le_mul_right _ (pow_pos hp D.card)
  linarith [Nat.mul_le_mul_left t (allowed_count D hb hl he hd hu),
    Nat.mul_le_mul_right (quota b D.card e) (hs D.card hd hu)]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
