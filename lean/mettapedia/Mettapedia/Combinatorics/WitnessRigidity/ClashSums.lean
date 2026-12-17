import Mettapedia.Combinatorics.WitnessRigidity.ClashEnergy

/-!
# Counting ordered pairs by their difference
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

open Energy Palette
variable {B I X Y : Type*} [Fintype B] [Fintype X] [Fintype I] [DecidableEq I]
  [DecidableEq Y] [Fintype Y]

theorem row (P : B × X → Y) : count P ≤ (Fintype.card B : ℤ) *
    ∑ b, count (fun x => P (b,x)) := by
  simp only [count,energy,mass,Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro y _
  simpa only [card_univ] using
    squared_sum (fun b => ∑ x, if P (b,x) = y then 1 else 0) univ
      (by intro b n; exact (n (mem_univ b)).elim)

theorem one (P : Vec I → Y) : count P =
    ∑ d, ∑ y, if P y = P (y+d) then (1:ℤ) else 0 := by
  simp only [count,collision,Fintype.sum_prod_type,one_mul]
  rw [sum_comm (f := fun d y => if P y = P (y+d) then (1:ℤ) else 0)]
  apply sum_congr rfl
  intro y _
  exact (Fintype.sum_equiv (Equiv.addLeft y)
    (fun d => if P y = P (y+d) then (1:ℤ) else 0)
    (fun t => if P y = P t then (1:ℤ) else 0) (fun d => rfl)).symm

theorem pairs (P : Input I → Y) (r : B → Vec I) :
    (∑ b, count (fun y => P (r b,y))) =
      ((∑ d, overlap P (fun z : B × Vec I => (r z.1,z.2)) d : ℕ) : ℤ) := by
  simp_rw [one]
  rw [sum_comm,Nat.cast_sum]
  apply sum_congr rfl
  intro d _
  unfold overlap
  rw [← sum_boole,Fintype.sum_prod_type]
  simp [rise]

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
