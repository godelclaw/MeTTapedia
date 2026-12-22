import Mettapedia.Combinatorics.WitnessRigidity.ChoiceQuadratic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A finite formulation of the ternary colour problem

This is an equivalence with the full statement at each size, including
mixed input terms, arbitrary output dimension and zero sites.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Choice.Ternary
abbrev K := ZMod 3
abbrev Word (m : ℕ) := Fin m → K × K

def good (m : ℕ) : Set (Word m) := {x | ∀ i, x i ≠ (1,2) ∧ x i ≠ (2,1)}

theorem seven (m : ℕ) : Nat.card (good m) = 7 ^ m := by
  let A := {p : K × K // p ≠ (1,2) ∧ p ≠ (2,1)}
  let e : good m ≃ (Fin m → A) :=
    { toFun := fun x i => ⟨x.val i,x.property i⟩
      invFun := fun y => ⟨fun i => (y i).val,fun i => (y i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_fun,Nat.card_fin,show Nat.card A = 7 from by
    rw [Nat.card_eq_fintype_card]; decide]

def joint {m : ℕ} (T : Forest (good m)) :=
  Safe (differences (quadratic K) (opposite (good m)))
    (T.requests K (quadratic K ∘ Subtype.val))

theorem reduction (m n : ℕ) :
    (∀ r : ℕ,
      let Y := Fin r → K
      ∀ (b : Y) (L : Word m →ₗ[K] Y) (B : Word m →ₗ[K] Word m →ₗ[K] Y),
        let P : Word m → Y := fun x => b + L x + B x x
        (∀ x ∈ good m, ∀ y, y ∉ good m → P x ≠ P y) →
          n ≤ Set.ncard (P '' good m)) ↔
    ∀ T : Forest (good m), joint T → T.edges + n ≤ 7 ^ m := by
  rw [← seven m]
  exact binary_quadratic K (good m) n

theorem sharp_iff :
    (∀ m r : ℕ,
      let K := ZMod 3
      let V := Fin m → K × K
      let Y := Fin r → K
      let good : Set V := {x | ∀ i, x i ≠ (1,2) ∧ x i ≠ (2,1)}
      ∀ (b : Y) (L : V →ₗ[K] Y) (B : V →ₗ[K] V →ₗ[K] Y),
        let P : V → Y := fun x => b + L x + B x x
        (∀ x ∈ good, ∀ y, y ∉ good → P x ≠ P y) →
          2 ^ m ≤ Set.ncard (P '' good)) ↔
    ∀ m (T : Forest (good m)), joint T → T.edges + 2 ^ m ≤ 7 ^ m :=
  forall_congr' fun m => reduction m (2 ^ m)

end Mettapedia.Combinatorics.WitnessRigidity.Choice.Ternary
