import Mettapedia.Combinatorics.WitnessRigidity.PaletteFloor

/-!
# Returning to pairs with two excluded opposite letters
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

def lettersMap (I : Type) : Input I →ₗ[F] (I → F × F) where
  toFun p i := (p.2 i,p.1 i-p.2 i)
  map_add' x y := by ext i <;> simp; ring
  map_smul' t p := by ext i <;> simp; ring

theorem valid_map {I : Type} (p : Input I) :
    (∀ i, lettersMap I p i ≠ (1,2) ∧ lettersMap I p i ≠ (2,1)) ↔ p ∈ legal I := by
  simp only [lettersMap,LinearMap.coe_mk,AddHom.coe_mk,← letters]
  change (∀ i, p.2 i + (p.1 i-p.2 i) = 0 → p.2 i = 0) ↔ Valid p.1 p.2
  simp [Valid]

theorem quadratic_data {X Y : Type*} [AddCommGroup X] [Module F X]
    [AddCommGroup Y] [Module F Y] (b : Y) (L : X →ₗ[F] Y) (B : X →ₗ[F] X →ₗ[F] Y) :
    Quadratic (fun x => b + L x + B x x) := by
  intro x y z
  simp only [polar,map_add,map_zero,LinearMap.add_apply]
  abel

theorem pair_floor (m r : ℕ) :
    let K := ZMod 3
    let V := Fin m → K × K
    let Y := Fin r → K
    let good : Set V := {x | ∀ i, x i ≠ (1,2) ∧ x i ≠ (2,1)}
    ∀ (b : Y) (L : V →ₗ[K] Y) (B : V →ₗ[K] V →ₗ[K] Y),
      let P : V → Y := fun x => b + L x + B x x
      (∀ x ∈ good, ∀ y, y ∉ good → P x ≠ P y) →
        lower m ≤ Set.ncard (P '' good) := by
  intro K V Y good b L B P h
  let f := lettersMap (Fin m)
  have g : Quadratic (P ∘ f) :=
    quad_pre (g := f) (f := P) (quadratic_data b L B) (by simp)
  have s : Separating (P ∘ f) := by
    intro x y e t
    apply (valid_map y).mp
    by_contra v
    exact h _ ((valid_map x).mpr t) _ v e
  have t := floor m (Fin m) (Fintype.card_fin m) _ g s
  apply t.trans
  classical
  refine Set.ncard_le_ncard ?_ ((Set.toFinite good).image P)
  rintro _ ⟨x,p,rfl⟩
  exact ⟨_,(valid_map x).mpr p,rfl⟩

theorem through_three (m r : ℕ) (n : m ≤ 3) :
    let K := ZMod 3
    let V := Fin m → K × K
    let Y := Fin r → K
    let good : Set V := {x | ∀ i, x i ≠ (1,2) ∧ x i ≠ (2,1)}
    ∀ (b : Y) (L : V →ₗ[K] Y) (B : V →ₗ[K] V →ₗ[K] Y),
      let P : V → Y := fun x => b + L x + B x x
      (∀ x ∈ good, ∀ y, y ∉ good → P x ≠ P y) →
        2^m ≤ Set.ncard (P '' good) := by
  simpa only [lower,n,ite_true] using pair_floor m r

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
