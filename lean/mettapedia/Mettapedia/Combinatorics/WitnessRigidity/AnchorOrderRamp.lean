import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderHorizon

/-!
# Integer potentials along two return paths with a common tail
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

namespace Fork

def ramp (H : ℕ) (s t : ℤ) (i : ℕ) :=
  max (s - (i:ℤ)*H) (min (s + (i:ℤ)*H) t)

theorem start (H : ℕ) (s t : ℤ) : ramp H s t 0 = s := by
  simp [ramp]

theorem finish {H n : ℕ} {s t : ℤ} (h : |t-s| ≤ (n:ℤ)*H) : ramp H s t n = t := by
  unfold ramp
  rw [abs_le] at h
  omega

theorem unit (H : ℕ) (s t : ℤ) (i : ℕ) :
    |ramp H s t (i+1) - ramp H s t i| ≤ H := by
  unfold ramp
  push_cast
  rw [abs_le,add_mul,one_mul]
  omega

structure Paths where
  l : ℕ
  x : ℕ
  b : ℕ
  left : 2 ≤ x
  right : 2 ≤ b
  join : l < b

namespace Paths

variable (G : Paths)

def sites := G.x + G.b - 1
def parent (i : ℕ) := if i = G.b then G.l else i-1

theorem descends (i : ℕ) (hi : 0 < i) : G.parent i < i := by
  unfold parent
  split
  · exact ‹i = G.b›.symm ▸ G.join
  omega

structure Values (G : Paths) (H : ℕ) where
  fst : ℤ
  snd : ℤ
  shared : ℤ
  tail : |shared| ≤ (G.l:ℤ)*H
  long : |fst-shared| ≤ (G.x:ℤ)*H
  short : |snd-shared| ≤ ((G.b-G.l:ℕ):ℤ)*H

variable {G} {H : ℕ}

namespace Values

variable (v : Values G H)

def potential (i : ℕ) :=
  if i ≤ G.l then ramp H 0 v.shared i
  else if i < G.b then ramp H v.shared v.snd (i-G.l)
  else ramp H v.shared v.fst (i+1-G.b)

theorem at_zero : v.potential 0 = 0 := by simp [potential,start]

theorem tail_end : v.potential G.l = v.shared := by
  rw [potential,ite_eq_left le_rfl]
  exact finish (by simpa using v.tail)

theorem first_arm (i : ℕ) (hi : G.b ≤ i) :
    v.potential i = ramp H v.shared v.fst (i+1-G.b) := by
  rw [potential,ite_eq_right (not_le_of_gt (G.join.trans_le hi)),ite_eq_right (not_lt.mpr hi)]

theorem second_arm (i : ℕ) (hl : G.l ≤ i) (hi : i < G.b) :
    v.potential i = ramp H v.shared v.snd (i-G.l) := by
  rcases hl.eq_or_lt with rfl|h
  · rw [tail_end,Nat.sub_self,start]
  rw [potential,ite_eq_right h.not_ge,ite_eq_left hi]

theorem down (i : ℕ) (hi : 0 < i) :
    |v.potential i - v.potential (G.parent i)| ≤ H := by
  rcases lt_trichotomy i G.b with h|rfl|h
  · rw [parent,ite_eq_right h.ne]
    rcases le_or_gt i G.l with hl|hl
    · rw [potential,ite_eq_left hl,potential,ite_eq_left (show i-1 ≤ G.l by omega)]
      simpa only [Nat.sub_add_cancel hi] using unit H 0 v.shared (i-1)
    rw [second_arm _ _ hl.le h,second_arm _ _ (by omega) (by omega)]
    simpa only [show i-1-G.l+1 = i-G.l by omega] using unit H v.shared v.snd (i-1-G.l)
  · rw [parent,ite_eq_left rfl,first_arm _ _ le_rfl,tail_end]
    simpa only [Nat.add_sub_cancel_left,start] using unit H v.shared v.fst 0
  rw [parent,ite_eq_right h.ne',first_arm _ _ h.le,first_arm _ _ (by omega)]
  simpa only [show i-1+1-G.b = i-G.b by omega,show i-G.b+1 = i+1-G.b by omega]
    using unit H v.shared v.fst (i-G.b)

end Values
end Paths

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
