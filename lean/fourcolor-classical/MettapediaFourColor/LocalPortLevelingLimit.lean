import MettapediaFourColor.LocalPortLevelingGain

/-!
# Fixed end words admit a cut lower bound on the number of rings
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Leveling
open Zigzag Rails

variable {l r : Ribbon} {n : ℕ} {a b : Colour}

theorem one (h : Line a b l r) (d : Colour) (m : ℕ) :
    (l.take m).count d ≤ (r.take m).count d + 1 := by
  -- Separate the prefix at the same column in both words.
  obtain ⟨c,x,y,e,p,_⟩ := Line.split (a := a) (c := b) (r := r)
    (l := l.take m) (s := l.drop m)
    (by rw [List.take_append_drop]; exact h)
  have f := p.perm.count_eq d
  have size := p.perm.length_eq
  simp only [List.length_cons,List.length_take] at size
  have pre : r.take m = x := by
    by_cases q : m ≤ l.length
    · have u : m = x.length := by omega
      rw [e,u,List.take_left]
    have small : l.take m = l := List.take_of_length_le (by omega)
    rw [small] at p
    have ht := h.perm.length_eq
    simp only [List.length_cons] at ht
    have z := congrArg List.length e
    rw [List.length_append] at z
    have d : y = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [List.take_of_length_le (by omega : r.length ≤ m),e,d,List.append_nil]
  rw [pre]
  simp only [List.count_cons] at f
  split_ifs at f <;> omega

theorem limit (p : Passage n l r) (d : Colour) (m : ℕ) :
    (l.take m).count d ≤ (r.take m).count d + n := by
  induction p with
  | nil => simp
  | step h _ ih =>
    obtain ⟨a,u⟩ := h
    have := one u d m
    omega

def pairs : ℕ → Ribbon
  | 0 => []
  | k+1 => 0 :: 0 :: 1 :: 1 :: pairs k

def runs (n : ℕ) : Ribbon :=
  List.replicate (4*n+2) 0 ++ [2] ++ List.replicate (4*n) 1 ++ [2]

def stripes (n : ℕ) : Ribbon := pairs n ++ [0,2,2,0] ++ pairs n

theorem blocks (d : Colour) (n : ℕ) :
    (pairs n).count d = (if d = 2 then 0 else 2*n) ∧ (pairs n).length = 4*n := by
  induction n with
  | zero => simp [pairs]
  | succ n ih =>
    rcases (by decide +kernel : ∀ i : Colour, i = 0 ∨ i = 1 ∨ i = 2) d with rfl|rfl|rfl <;>
      simp [pairs,ih.1,ih.2] <;> omega

theorem fixed {m : ℕ} (p : Passage m (runs n) (stripes n)) : 2*n ≤ m := by
  obtain ⟨c,h⟩ := blocks 0 n
  have cut := limit p 0 (pairs n).length
  have v : (stripes n).take (pairs n).length = pairs n := by
    rw [stripes,List.append_assoc,List.take_left]
  have u : (runs n).take (pairs n).length = List.replicate (4*n) 0 := by
    rw [runs,h,List.append_assoc,List.append_assoc,List.take_append_of_le_length
      (by simp),List.take_replicate,Nat.min_eq_left (by omega)]
  rw [v,u,c,List.count_replicate] at cut
  simp at cut
  omega

end Leveling

end
end FourColor.Augment.Local.Port.Height
