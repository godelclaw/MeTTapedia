import Mettapedia.Combinatorics.WitnessRigidity.NormalSpaceRank

/-!
# A classification in arbitrary codomain dimension from derivative and square ranks
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.NormalSpace
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord


theorem ternary (m r : ℕ) :
    let K := ZMod 3
    let V := Fin m → K × K
    let Y := Fin r → K
    let good : Set V := {x | ∀ i, x i ≠ (1,2) ∧ x i ≠ (2,1)}
    ∀ (b : Y) (L : V →ₗ[K] Y) (B : V →ₗ[K] V →ₗ[K] Y),
      let P : V → Y := fun x => b + L x + B x x
      let v : Fin m → V := fun i => Pi.single i (1,-1)
      let w : Fin m → Y := fun i => B (v i) (v i)
      (∀ x ∈ good, ∀ y, y ∉ good → P x ≠ P y) →
      (∀ x, (∀ i, (x i).1 + (x i).2 ≠ 0) →
        finrank K (L + B x + B.flip x).range ≤ m) →
      LinearIndependent K w →
      L = 0 ∧ Set.ncard (P '' good) = 2 ^ m ∧
        ∃ t : Fin m → K, ∀ x, P x = b + ∑ i, (((x i).1 - t i * ((x i).1 + (x i).2))^2 -
          ((x i).1 + (x i).2)^2) • w i := by
  intro K V Y good b L B P v w sep h ind
  have p : Test b L B := ⟨sep,fun c s => (h c s).trans_eq (Fintype.card_fin m).symm⟩
  have z := large p ind
  obtain ⟨e,_,u⟩ := classify p z
  have r := count p z
  rw [Fintype.card_fin] at r
  exact ⟨e,r,u⟩

end Mettapedia.Combinatorics.WitnessRigidity.NormalSpace
