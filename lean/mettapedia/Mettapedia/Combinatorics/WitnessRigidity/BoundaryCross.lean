import Mettapedia.Combinatorics.WitnessRigidity.BoundaryRectangle

/-!
# Excluding cancellation between two lost readings

If their sum vanishes on the opposite corner then on the side
where only one survives, its square retains an extra order.
This costs at least twice the minimum on that side.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


omit [Fintype ι] in
theorem cross_product (d : cut F i b u = 0) (e : cut F j c (f*g) = 0) (fu : ∀ x, f x = 0 → u x = 0)
    (z : box i j (!b) (!c) (u+f*g) = 0) :
    (u+f*g)*g = box i j b (!c) f*g*g := by
  funext x
  have a := congrFun d x
  have t := congrFun e x
  have q := congrFun z x
  by_cases k : onSide i b x <;> by_cases l : onSide j c x <;>
    simp only [box_apply,cut_apply,other,k,l,not_true_eq_false,not_false_eq_true,
      ite_true,ite_false,Pi.zero_apply,Pi.add_apply,Pi.mul_apply] at a t q ⊢
  · simp [t,a]
  · simp [a]
  · simp [t]
    exact (mul_eq_zero.mp t).elim (fun w => by simp [fu x w]) (fun w => by simp [w])
  simp [q]

theorem no_cross (p : Pivot f (insert i (insert j Y))) (hi : i ∉ insert j Y) (hj : j ∉ Y)
    (l : u ∈ lost (residualSpace f (insert i (insert j Y))) i b)
    (k : v ∈ lost (residualSpace f (insert i (insert j Y))) j c)
    (z : box i j (!b) (!c) (u+v) = 0)
    (lt : charge Y.card (weight (box i j b (!c) f)) < 4) :
    box i j b (!c) (u+v) = 0 := by
  obtain ⟨g,d,rfl⟩ := full f _ v k.1
  have cp := cross_product (LinearMap.mem_ker.mp l.2) (LinearMap.mem_ker.mp k.2) (by
    obtain ⟨h,_,rfl⟩ := full f _ u l.1
    intro x hx
    simp [hx]) z
  have o := (full f _).order p
  rw [card_insert_of_notMem hi,card_insert_of_notMem hj,Nat.add_sub_cancel] at o
  have square : Vanishes (box i j b (!c) f*g*g) Y.card := by
    rw [← cp]
    exact Vanishes.mul_linear (m := Y.card+1) (o (Submodule.add_mem _ l.1 k.1)) d.linear
  rw [map_add,box_apply,LinearMap.mem_ker.mp l.2,map_zero,zero_add,from_other k,
    cut_mul]
  have eq : box i j b (!c) f * g = cut F i b f * g := by
    rw [box_apply,← cut_mul,← cut_mul]
    exact from_other k b
  rw [← eq]
  by_contra nz
  have r : Direction (box i j b (!c) f) Y g Y.card :=
    ⟨branch_centered (branch_centered d hi _) hj _,live_iff.mpr nz,by
      rw [eq,← cut_mul]
      exact order (o k.1) i b⟩
  exact (charge_order.mp lt).not_ge (r.constant (branch_pivot (branch_pivot p hi b) hj _) square)

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
