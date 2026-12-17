import Mettapedia.Combinatorics.WitnessRigidity.TriadSlack

/-!
# Bounding all mixed terms left after deleting at most two sites
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Triad

open Lift

variable {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  {q : X → Y} (E : X)

theorem in_four (h : Quadratic q) (e : q 0 = 0) {x y u v : X} (hu : q u = 0)
    (hv : q v = 0) (p : Can q E (u+v)) (a : polar q E u ∈ sub q E x y)
    (b : polar q E v ∈ sub q E x y) : polar q u v ∈ sub q E x y := by
  obtain ⟨t,r⟩ := p
  have z : q (t • E) ∈ sub q E x y := slack_le E x y
    ((Submodule.Quotient.mk_eq_zero _).mp ((view E h e).erase t))
  rw [sum_value e,sum_value e u v,hu,hv,zero_add,zero_add,symmetric (u+v)] at r
  have k : polar q (t • E) (u+v) = t • (polar q E u+polar q E v) := by
    rw [symmetric]
    change h.lin (u+v) (t • E) = _
    rw [map_smul,Quadratic.lin_apply,symmetric,h]
  rw [k,add_assoc] at r
  rw [eq_neg_of_add_eq_zero_left r]
  exact (sub q E x y).neg_mem ((sub q E x y).add_mem z ((sub q E x y).smul_mem t
    ((sub q E x y).add_mem a b)))

variable {I : Type*}

theorem mixed_plane (h : Quadratic q) (e : q 0 = 0) {S : I → X → Prop}
    (ok : ∀ i u, S i u → q u = 0)
    (pair : ∀ i j, i ≠ j → ∀ u, S i u → ∀ v, S j v → Can q E (u+v))
    (p : Flat (view E h e).axis S) :
    ∃ (C : Finset I) (U : Submodule F Y), #C ≤ 2 ∧ finrank F U ≤ 4 ∧
      ∀ i ∉ C, ∀ j ∉ C, i ≠ j → ∀ u, S i u → ∀ v, S j v → polar q u v ∈ U := by
  obtain ⟨C,x,y,t,f⟩ := p
  exact ⟨C,sub q E x y,t,sub_small E x y,fun i a j b ne u r v s =>
    in_four E h e (ok i u r) (ok j v s) (pair i j ne _ r _ s)
      (sub_contains E h e (f i a _ r)) (sub_contains E h e (f j b _ s))⟩

end Triad
end Mettapedia.Combinatorics.WitnessRigidity
