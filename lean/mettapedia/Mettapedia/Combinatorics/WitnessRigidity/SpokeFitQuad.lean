import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.RingTheory.IntegralDomain

/-!
# Four explicit scalars for support certificates

Use the basis 1, ω with ω² = ω + 1 in characteristic two. All ring
laws and cancellation are finite tables. The field structure follows
from finiteness and the integral domain property.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpokeFit

inductive Quad
  | z | e | w | v
  deriving DecidableEq

namespace Quad

instance : Fintype Quad := ⟨{z, e, w, v}, by intro a; cases a <;> simp⟩

instance : Zero Quad := ⟨z⟩
instance : One Quad := ⟨e⟩
instance : Neg Quad := ⟨id⟩

instance : Add Quad := ⟨fun
  | z, a | a, z => a
  | e, e | w, w | v, v => z
  | e, w | w, e => v
  | e, v | v, e => w
  | w, v | v, w => e⟩

instance : Mul Quad := ⟨fun
  | z, _ | _, z => z
  | e, a | a, e => a
  | w, w => v
  | v, v => w
  | w, v | v, w => e⟩

instance : CommRing Quad :=
  CommRing.ofMinimalAxioms (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem left : ∀ a b c : Quad, a ≠ 0 → a * b = a * c → b = c := by decide

instance : IsDomain Quad where
  exists_pair_ne := ⟨z, e, by decide⟩
  mul_left_cancel_of_ne_zero := fun {a} ha {b c} h => left a b c ha h
  mul_right_cancel_of_ne_zero := fun {a} ha {b c} h => left a b c ha (by
    simpa only [mul_comm a] using h)

instance : Field Quad := Fintype.fieldOfDomain Quad

theorem size : Fintype.card Quad = 4 := by decide
theorem two : (2 : Quad) = 0 := by decide
theorem root : w ^ 2 = w + 1 ∧ w ^ 3 = 1 ∧ w ≠ 1 := by decide

def ofCode (n : ℕ) : Quad :=
  match n % 4 with
  | 0 => z
  | 1 => e
  | 2 => w
  | _ => v

end Quad
end Mettapedia.Combinatorics.WitnessRigidity.SpokeFit
