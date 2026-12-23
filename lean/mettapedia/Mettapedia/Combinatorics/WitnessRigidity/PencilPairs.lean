import Mettapedia.Combinatorics.WitnessRigidity.PencilVertical

/-!
# The ternary pair bound in arbitrary output dimension
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Pencil
open scoped Classical
open Finset Module Cross Cross.Ternary
variable {I Y : Type*} [AddCommGroup Y] [Module F Y]

variable [Fintype I] [DecidableEq I]

theorem sharp (d : Y) (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (a : Flat B) (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y) :
    2 ^ Fintype.card I ≤ (eval d L B '' {x | legal x}).ncard := by
  apply (signs_bound (eval d L B ∘ base) (support d L B a sep) (part_affine L B)).trans
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ ((Set.toFinite _).image _)
  intro x hx
  obtain ⟨⟨s,y⟩,_,rfl⟩ := mem_image.mp hx
  refine ⟨base (sign ∘ s) + up I y,(mem _ _).mpr ?_,split d L B a _ _⟩
  exact fun i e => False.elim ((by decide : ∀ b, sign b ≠ 0) (s i) e)

theorem ternary (m r : ℕ) :
    let K := ZMod 3
    let V := Fin m → K × K
    let Y := Fin r → K
    let good : Set V := {x | ∀ i, x i ≠ (1,2) ∧ x i ≠ (2,1)}
    ∀ (b : Y) (L : V →ₗ[K] Y) (B : V →ₗ[K] V →ₗ[K] Y),
      let P : V → Y := fun x => b + L x + B x x
      (∀ y : Fin m → K, B (fun i => (y i,-y i)) (fun i => (y i,-y i)) = 0) →
      (∀ x ∈ good, ∀ y, y ∉ good → P x ≠ P y) → 2 ^ m ≤ Set.ncard (P '' good) := by
  intro K V Y good b L B P a sep
  have t := sharp b L B a sep
  rw [Fintype.card_fin] at t
  exact t

end Mettapedia.Combinatorics.WitnessRigidity.Pencil
