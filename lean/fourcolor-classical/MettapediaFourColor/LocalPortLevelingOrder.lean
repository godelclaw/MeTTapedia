import MettapediaFourColor.LocalPortLevelingSettle

/-!
# Prefix discrepancy on each bank with a prescribed cyclic offset
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Leveling
open Zigzag Rails

variable {k : ℕ} {l r : List (Rails.Port (Fin k))} {w : Rails.Word (Fin k)}

def bank (k : ℕ) (s : Bool) := List.ofFn (fun i : Fin k => (s,i))

theorem numbered (s : Bool) : (bank k s).Nodup :=
  List.nodup_ofFn.mpr fun _ _ e => congrArg Prod.snd e

theorem on_bank (s : Bool) (i : Rails.Port (Fin k)) : i ∈ bank k s ↔ i.1 = s := by
  rcases i with ⟨b,i⟩
  simp [bank,List.mem_ofFn,eq_comm]

def loop (k j : ℕ) :=
  bank k true ++ ((bank k false).rotate j).reverse

theorem numbering (k j : ℕ) : (loop k j).Nodup ∧ ∀ i, i ∈ loop k j := by
  have n := ((bank k false).rotate_perm j).nodup_iff.mpr (numbered false)
  constructor
  · rw [loop,List.nodup_append]
    refine ⟨numbered true,List.nodup_reverse.mpr n,?_⟩
    rintro i h _ t rfl
    rw [List.mem_reverse,List.mem_rotate,on_bank] at t
    rw [on_bank] at h
    simp [h] at t
  rintro ⟨b,i⟩
  cases b <;> simp [loop,on_bank]

def error (s : Ribbon) (d : Colour) : ℤ := 3 * (s.count d : ℤ) - s.length

def Uniform (s : Ribbon) :=
  ∀ (n : ℕ) (d : Colour), (error (s.take n) d).natAbs ≤ 9

theorem evaluate (w : Rails.Word (Fin k)) (d : Colour) (s : Bool)
    (u : ∀ i ∈ l, i.1 = s) :
    score l w d = if s then error (l.map w) d else -error (l.map w) d := by
  induction l with
  | nil => simp [score,error]
  | cons i l ih =>
    have t := ih fun j h => u j (.tail _ h)
    have h := u i (.head _)
    cases s <;> simp only [score,error,List.map_cons,List.sum_cons,List.length_cons,
      List.count_cons,term,wt,h,ite_true,ite_false,Bool.false_eq_true,beq_iff_eq,
      Nat.cast_add,Nat.cast_one] at t ⊢ <;> split_ifs <;> omega

theorem opening (w : Rails.Word (Fin k)) (s : Bool) :
    (bank k s).map w = readBank w s := by rw [bank,List.map_ofFn]; rfl

theorem first_uniform {j : ℕ} (u : ∀ z, Control (loop k j) w z 9) :
    Uniform (readBank w true) := by
  intro n d
  let L := bank k true
  let R := ((bank k false).rotate j).reverse
  have h := u d (L.take n) (L.drop n ++ R) (by rw [← List.append_assoc,List.take_append_drop]; rfl)
  have left (i) (v : i ∈ L.take n) : i.1 = true :=
    (on_bank true _).mp (List.mem_of_mem_take v)
  rw [evaluate _ _ _ left,ite_eq_left rfl,List.map_take] at h
  rwa [← opening]

end Leveling

end
end FourColor.Augment.Local.Port.Height
