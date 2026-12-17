import Mettapedia.Combinatorics.WitnessRigidity.Affine
import Mettapedia.Combinatorics.WitnessRigidity.ObservationDegree

/-!
# Quadratic systems with ternary auxiliary coordinates

The allowed pairs in coordinates x = a+b, y = a are exactly those with
support of y contained in support of x. The polar is additive in either
variable for a quadratic system, including systems with linear terms.
All equations share the same witness.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Lift

variable {I X Y Z : Type*}

abbrev Vec (I : Type*) := I → F

def Valid (x y : Vec I) : Prop := ∀ i, x i = 0 → y i = 0

def Exact [Zero Y] (q : Vec I × Vec I × Z → Y) : Prop :=
  ∀ x y, (∃ z, q (x,y,z) = 0) ↔ Valid x y

theorem letters (a b : F) :
    (a+b = 0 → a = 0) ↔ (a,b) ≠ (1,2) ∧ (a,b) ≠ (2,1) := by
  revert a b
  decide

theorem allowed (a b : Vec I) :
    Valid (a+b) a ↔ ∀ i, (a i,b i) ≠ (1,2) ∧ (a i,b i) ≠ (2,1) :=
  forall_congr' fun _ => letters _ _

section Polar

variable [AddCommGroup X] [AddCommGroup Y] {q : X → Y}

def polar (q : X → Y) (u v : X) := q (u+v) - q u - (q v - q 0)

def Quadratic (q : X → Y) : Prop :=
  ∀ u v w, polar q u (v+w) = polar q u v + polar q u w

theorem symmetric (u v : X) : polar q u v = polar q v u := by
  unfold polar
  rw [add_comm u v]
  abel

theorem Quadratic.left (h : Quadratic q) (u v w : X) :
    polar q (u+v) w = polar q u w + polar q v w := by
  rw [symmetric,h,symmetric (q := q) w u,symmetric (q := q) w v]

theorem increment {x : X} (hx : q x = 0) (v : X) :
    q (x+v) = 0 ↔ polar q v x = q 0 - q v := by
  rw [symmetric]
  simp [polar,hx,sub_eq_add_neg]

end Polar

theorem trit_scale {U V : Type*} [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V] {p : U → V} (h : ∀ a b, p (a+b) = p a + p b)
    (t : F) (x : U) : p (t • x) = t • p x := by
  have he : ∀ z : F, z = 0 ∨ z = 1 ∨ z = 1 + 1 := by decide
  have hz : p 0 = 0 := by simpa using (h 0 0).symm
  rcases he t with rfl|rfl|rfl <;> simp [add_smul,hz,h]

end Mettapedia.Combinatorics.WitnessRigidity.Lift
