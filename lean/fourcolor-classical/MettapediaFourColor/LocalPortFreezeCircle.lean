import MettapediaFourColor.LocalPortFreezeArray
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Fin
import MettapediaFourColor.ListRotationTransport

/-!
# Two interleaved copies of a cycle viewed from opposite sides
-/
namespace FourColor.Augment.Local.Port.Vertex.Freeze
open SimpleGraph Relation Equiv Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Equiv.Perm
variable {I : Type}

structure Circle (I : Type) where
  spin : Perm I
  root : I
  different : ∀ i, spin i ≠ i
  connected : ∀ i j, spin.SameCycle i j
  marked : Finset I

theorem advance [Finite I] {f : Perm I} {x y : I} (h : f.SameCycle x y) :
    ReflTransGen (fun i j => f i = j) x y := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rw [pow_zero]; exact .refl
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply]
    exact ih.tail rfl

namespace Circle
variable (c : Circle I) (s : Bool)

def turn : Perm I := if s then c.spin⁻¹ else c.spin

@[simp] theorem turn_turn (i : I) : c.turn (!s) (c.turn s i) = i := by
  cases s <;> simp [turn]

@[simp] theorem turn_back (i : I) : c.turn s (c.turn (!s) i) = i := by
  cases s <;> simp [turn]

@[simp] theorem moves (i : I) : c.turn s i ≠ i := by
  cases s
  · exact c.different i
  intro h
  change c.spin.symm i = i at h
  exact c.different i ((congrArg c.spin h).symm.trans (c.spin.apply_symm_apply i))

theorem round (i j : I) : (c.turn s).SameCycle i j := by
  cases s
  · exact c.connected _ _
  exact sameCycle_inv.mpr (c.connected _ _)

def roll : Perm (I × Bool) where
  toFun
    | (i,false) => (i,true)
    | (i,true) => (c.turn s i,false)
  invFun
    | (i,false) => (c.turn (!s) i,true)
    | (i,true) => (i,false)
  left_inv := by rintro ⟨i,_|_⟩ <;> simp
  right_inv := by rintro ⟨i,_|_⟩ <;> simp

@[simp] theorem head (i : I) : c.roll s (i,false) = (i,true) := rfl
@[simp] theorem tail (i : I) : c.roll s (i,true) = (c.turn s i,false) := rfl
@[simp] theorem before (i : I) : (c.roll s).symm (i,false) = (c.turn (!s) i,true) := rfl
@[simp] theorem after (i : I) : (c.roll s).symm (i,true) = (i,false) := rfl

@[simp] theorem back_moves (i : I) : i ≠ c.turn s i := (c.moves s i).symm
@[simp] theorem roll_moves (v : I × Bool) : c.roll s v ≠ v := by
  rcases v with ⟨i,_|_⟩ <;> simp

@[simp] theorem back_roll (v : I × Bool) : (c.roll s).symm v ≠ v := by
  rcases v with ⟨i,_|_⟩ <;> simp

@[simp] theorem apart (v : I × Bool) : (c.roll s).symm v ≠ c.roll s v := by
  rcases v with ⟨i,_|_⟩ <;> simp

theorem through [Finite I] (i j : I) : (c.roll s).SameCycle (i,false) (j,false) := by
  induction advance (c.round s i j) with
  | refl => exact SameCycle.rfl
  | @tail a b _ e ih =>
    change c.turn s a = b at e
    subst b
    change (c.roll s).SameCycle _ ((c.roll s) ((c.roll s) (a,false)))
    exact sameCycle_apply_right.mpr (sameCycle_apply_right.mpr ih)

theorem one [Finite I] (x y : I × Bool) : (c.roll s).SameCycle x y := by
  have t (i : I) (a : Bool) : (c.roll s).SameCycle (i,false) (i,a) := by
    cases a
    · exact SameCycle.rfl
    exact sameCycle_apply_right.mpr SameCycle.rfl
  exact ((t x.1 x.2).symm.trans (c.through s x.1 y.1)).trans (t y.1 y.2)

variable [Fintype I] [DecidableEq I]

def cycle := (c.roll s).toList (c.root,false)

@[simp] theorem mem_cycle (i : I × Bool) : i ∈ c.cycle s :=
  mem_toList_iff.mpr ⟨c.one _ _ _,mem_support.mpr (c.roll_moves _ _)⟩

theorem unique : (c.cycle s).Nodup := nodup_toList _ _

theorem length : (c.cycle s).length = Fintype.card I * 2 := by
  have t : (c.cycle s).toFinset = Finset.univ := by ext; simp
  rw [← List.toFinset_card_of_nodup (c.unique s),t]
  simp

theorem rotate (i : I × Bool) : (c.cycle s).formPerm i = c.roll s i := by
  unfold cycle
  rw [formPerm_toList,(c.one s (c.root,false) i).cycleOf_apply]

end Circle

end
end FourColor.Augment.Local.Port.Vertex.Freeze
