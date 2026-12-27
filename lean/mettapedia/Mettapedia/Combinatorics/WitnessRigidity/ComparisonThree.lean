import Mettapedia.Combinatorics.WitnessRigidity.ComparisonTests

/-!
# Necessity of the square test and the full equivalence
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Comparison
open Finset
open scoped Classical

variable {X Y I : Type*}

noncomputable section

variable {Q : Map X Y I} {x z : X} {y w : Y}

theorem passes.force (ok : passes Q)
    (ac : Q x y ≠ Q x w) (bc : Q z w ≠ Q x w) (i : I)
    (e : Q x y i = Q z w i) : Q z y i = Q x y i := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ac
  obtain ⟨k,hk⟩ := Function.ne_iff.mp bc
  let p := (i,Q x y i)
  let q := (j,Q x y j)
  let r := (k,Q z w k)
  have A : probe p q r (Q x y) := ⟨rfl,Or.inl rfl⟩
  have B : probe p q r (Q z w) := ⟨e.symm,Or.inr rfl⟩
  have C : ¬ probe p q r (Q x w) := fun h =>
    h.2.elim (fun t => hj t.symm) (fun t => hk t.symm)
  exact (((ok p q r).nested x z y w A B).resolve_left C).1

theorem passes.diagonal (ok : passes Q)
    (n : ¬touches (Q x y) (Q z w) (Q x w) (Q z y))
    (i : I) (e : Q x y i = Q z w i) :
    Q z y i = Q x y i ∧ Q x w i = Q x y i := by
  unfold touches at n
  push Not at n
  exact ⟨ok.force n.1 n.2.2.1 i e,(ok.force n.2.2.2 n.2.1 i e.symm).trans e.symm⟩

theorem bit_balance : ∀ a b c d,
    (a = b → d = a ∧ c = a) → (c = d → b = c ∧ a = c) →
    bit a + bit b = bit c + bit d := by
  unfold bit
  decide +kernel

theorem passes.squares (ok : passes Q) : squares Q := by
  intro x z y w
  refine or_iff_not_imp_left.mpr fun n i => ?_
  have rev : ¬touches (Q x w) (Q z y) (Q x y) (Q z w) := by
    unfold touches at *
    grind
  exact bit_balance _ _ _ _ (ok.diagonal n i) (ok.diagonal rev i)

theorem three [Fintype X] : preserves Q ↔ passes Q :=
  ⟨preserves.passes,fun h => h.squares.preserves⟩

theorem square_test [Fintype X] : preserves Q ↔ squares Q :=
  ⟨fun h => h.passes.squares,squares.preserves⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Comparison
