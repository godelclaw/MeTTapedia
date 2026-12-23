import Mettapedia.Combinatorics.WitnessRigidity.GraphFlatSharp

/-!
# The graph criterion in the original coordinates
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.GraphFlat
open scoped Classical
open Finset Module Cross Cross.Ternary


theorem ternary (m r k h : ℕ) (e : Fin m ≃ Fin k ⊕ Fin h) :
    let K := ZMod 3
    let V := Fin m → K × K
    let Y := Fin r → K
    let good : Set V := {x | ∀ i, x i ≠ (1,2) ∧ x i ≠ (2,1)}
    ∀ (b : Y) (L : V →ₗ[K] Y) (B : V →ₗ[K] V →ₗ[K] Y)
      (D : ((Fin k → K) × (Fin h → K)) →ₗ[K] (Fin h → K)),
      let P : V → Y := fun x => b + L x + B x x
      let g := fun p : (Fin k → K) × (Fin h → K) => fun i : Fin m =>
        Sum.elim (fun j => (p.1 j,-p.1 j)) (fun j => (D p j,p.2 j-D p j)) (e i)
      (∀ p, B (g p) (g p) = 0) →
      (∀ x ∈ good, ∀ y, y ∉ good → P x ≠ P y) → 2 ^ m ≤ Set.ncard (P '' good) := by
  intro K V Y good b L B D P g f sep
  have t := sharp e D b L B f sep
  rw [Fintype.card_fin] at t
  exact t

end Mettapedia.Combinatorics.WitnessRigidity.GraphFlat
