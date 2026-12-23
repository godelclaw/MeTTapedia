import Mettapedia.Combinatorics.WitnessRigidity.AnisotropicExclude

/-!
# Minimum derivative rank and a vertical test at zero
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Anisotropic
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord NormalSpace Twins
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I} {e : F} {α β : Form Y}

variable [Fintype I]

theorem equivalence (p : Test d L B) :
    (∀ i, L (upright i) = 0) ↔ L = 0 := by
  refine ⟨fun l => ?_,fun z i => by simp [z]⟩
  exact (classify p (large p (independence (vertical p l) p))).1

theorem criterion (p : Test d L B) :
    Regular B ↔ L = 0 :=
  ⟨fun r => (classify p (large p (independence r p))).1,
    fun z => vertical p ((equivalence p).mpr z)⟩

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
      (∀ i, L (v i) = 0) →
      LinearIndependent K w ∧
      L = 0 ∧ Set.ncard (P '' good) = 2 ^ m ∧
        ∃ t : Fin m → K, ∀ x, P x = b + ∑ i, (((x i).1 - t i * ((x i).1 + (x i).2))^2 -
          ((x i).1 + (x i).2)^2) • w i := by
  intro K V Y good b L B P v w sep h l
  have p : Test b L B := ⟨sep,fun c s => (h c s).trans_eq (Fintype.card_fin m).symm⟩
  have ind := independence (vertical p l) p
  exact ⟨ind,NormalSpace.ternary m r b L B sep h ind⟩

end Mettapedia.Combinatorics.WitnessRigidity.Anisotropic
