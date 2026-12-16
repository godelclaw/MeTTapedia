import Mettapedia.Combinatorics.WitnessRigidity.LayerTransfer

/-!
# Independent factors in an interpolation problem

Multiplying tables adds both labels and multiplies the evaluations.
The prescribed value may depend on the sum of the weights across
all factors. An equivalence on one factor therefore remains valid
inside an arbitrary larger product.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LayerClosure

variable {K X Y Z : Type*} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
  {A : Table K X} {B : Table K Y} {C : Table K Z} {d : ℕ}

def Table.prod (A : Table K X) (B : Table K Y) : Table K (X × Y) where
  wt x := A.wt x.1 + B.wt x.2
  eval x t := A.eval x.1 t.1 * B.eval x.2 t.2

scoped infixr:65 " ×ᵂ " => Table.prod

variable {W : Type*} [Fintype W] {D : Table K W}

def independent (R : Y → X → K) (S : W → Z → K) (y : Y × W) (x : X × Z) : K :=
  R y.1 x.1 * S y.2 x.2

omit [Fintype X] [Fintype Y] [Fintype Z] [Fintype W] in
theorem Preserves.prod {R : Y → X → K} {S : W → Z → K}
    (h : Preserves A B R) (k : Preserves C D S) :
    Preserves (A ×ᵂ C) (B ×ᵂ D) (independent R S) := by
  rintro ⟨y,w⟩ ⟨x,z⟩ ne
  exact congrArg₂ (· + ·) (h y x (left_ne_zero_of_mul ne)) (k w z (right_ne_zero_of_mul ne))

omit [Fintype Y] in
theorem independent_sum (a c : X → K) (b e : Z → K) :
    (∑ x : X × Z, a x.1 * b x.2 * (c x.1 * e x.2)) =
      (∑ x, a x * c x) * (∑ z, b z * e z) := by
  rw [Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  exact sum_congr rfl fun z _ => mul_mul_mul_comm _ _ _ _

theorem Transfer.prod (h : Transfer A B) (k : Transfer C D) : Transfer (A ×ᵂ C) (B ×ᵂ D) := by
  obtain ⟨R,P,hw,hg,unit,int⟩ := h
  obtain ⟨S,Q,hw',hg',unit',int'⟩ := k
  refine ⟨_,_,hw.prod hw',hg.prod hg',?_,?_⟩
  · intro y
    rw [Fintype.sum_prod_type]
    simp [independent,← mul_sum,unit',unit]
  intro y t
  exact (independent_sum _ _ _ _).trans
    ((congrArg₂ (· * ·) (int y.1 t.1) (int' y.2 t.2)).trans (independent_sum _ _ _ _).symm)

theorem Equivalent.prod (h : Equivalent A B) (k : Equivalent C D) :
    Equivalent (A ×ᵂ C) (B ×ᵂ D) :=
  ⟨h.forward.prod k.forward,h.backward.prod k.backward⟩

theorem Equivalent.assoc (A : Table K X) (B : Table K Y) (C : Table K Z) :
    Equivalent ((A ×ᵂ B) ×ᵂ C) (A ×ᵂ B ×ᵂ C) :=
  reindex (Equiv.prodAssoc X Y Z) (fun _ => (add_assoc _ _ _).symm)
    (fun _ _ => (mul_assoc _ _ _).symm)

theorem Equivalent.comm (A : Table K X) (B : Table K Y) :
    Equivalent (A ×ᵂ B) (B ×ᵂ A) :=
  reindex (Equiv.prodComm X Y) (fun _ => add_comm _ _) (fun _ _ => mul_comm _ _)

theorem Equivalent.swap (A : Table K X) (B : Table K Y) (C : Table K Z) :
    Equivalent (A ×ᵂ B ×ᵂ C) (B ×ᵂ A ×ᵂ C) :=
  (assoc A B C).symm.trans (((comm A B).prod (refl C)).trans (assoc _ _ _))

end LayerClosure

end Mettapedia.Combinatorics.WitnessRigidity
