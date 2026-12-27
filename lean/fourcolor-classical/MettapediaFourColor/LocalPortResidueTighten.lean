import MettapediaFourColor.LocalPortResidueWrite

/-!
# Forced equalities of three unit currents

Over the three residues a sum of three units can vanish only if
all three agree. The relation need not come from a single triangle.
It can follow from the equations of the entire network.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceOrbitIncidence
open SphericalTurns
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {I : Type*} {W U : Submodule K (I → K)} {F T : Finset I}
  {i j k : I} {a b : K}

def Fits (T : Finset I) (x : I → K) : Prop := ∀ i ∈ T, x i ≠ 0

def Works (W : Submodule K (I → K)) (T : Finset I) : Prop := ∃ x ∈ W, Fits T x

structure Triple (W : Submodule K (I → K)) (F : Finset I) (i j k : I) (a b : K) :
    Prop where
  left : i ∈ F
  right : j ∈ F
  last : k ∈ F
  first_unit : a ≠ 0
  second_unit : b ≠ 0
  balance : ∀ x ∈ W, x i + a * x j + b * x k = 0

def restrict (W : Submodule K (I → K)) (i j : I) (a : K) :
    Submodule K (I → K) where
  carrier := {x | x ∈ W ∧ x i = a * x j}
  add_mem' := by
    rintro x y ⟨p,h⟩ ⟨q,g⟩
    exact ⟨W.add_mem p q,by simp only [Pi.add_apply,h,g,mul_add]⟩
  zero_mem' := ⟨W.zero_mem,by simp⟩
  smul_mem' := by
    rintro c x ⟨p,h⟩
    exact ⟨W.smul_mem c p,by simp only [Pi.smul_apply,smul_eq_mul,h,mul_left_comm c a]⟩

theorem agree : ∀ x y z : K, x ≠ 0 → y ≠ 0 → z ≠ 0 → x + y + z = 0 → x = y :=
  by decide +kernel

theorem Triple.force (t : Triple W F i j k a b) {x : I → K} (p : x ∈ W) (h : Fits F x) :
    x ∈ restrict W i j a := by
  refine ⟨p,agree _ _ _ (h _ t.left) ?_ ?_ (t.balance _ p)⟩
  · exact mul_ne_zero t.first_unit (h _ t.right)
  · exact mul_ne_zero t.second_unit (h _ t.last)

inductive Tighten (F : Finset I) (W : Submodule K (I → K)) :
    Submodule K (I → K) → Prop
  | start : Tighten F W W
  | step {U : Submodule K (I → K)} {i j k : I} {a b : K} : Tighten F W U → Triple U F i j k a b →
      Tighten F W (restrict U i j a)

theorem Tighten.subspace (t : Tighten F W U) : U ≤ W := by
  induction t with
  | start => exact le_rfl
  | step _ _ ih => exact fun _ h => ih h.1

theorem Tighten.exact (t : Tighten F W U) {x : I → K} (h : Fits F x) :
    x ∈ U ↔ x ∈ W := by
  refine ⟨fun p => t.subspace p,?_⟩
  intro p
  induction t with
  | start => exact p
  | step _ s ih => exact s.force ih h

theorem Tighten.works (t : Tighten F W U) : Works U F ↔ Works W F := by
  constructor
  · rintro ⟨x,p,h⟩
    exact ⟨x,t.subspace p,h⟩
  rintro ⟨x,p,h⟩
  exact ⟨x,(t.exact h).mpr p,h⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
