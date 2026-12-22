import Mettapedia.Combinatorics.WitnessRigidity.TallyAxes

/-!
# An unconditional check on the counting argument

The single primary family recovers the strict half bound from
the OpenGoat Jacobian argument (409cac8ba66d). This is a baseline
for extensions that use the quadratic values within a class.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Tally
open Finset Module Cross Cross.Ternary
variable {I Y T : Type*} [AddCommGroup Y] [Module F Y] [Fintype I] [Fintype T]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y} {c : Word I}

theorem baseline (sep : ∀ x, legal x → ∀ y, ¬ legal y → eval d L B x ≠ eval d L B y) :
    3 ^ Fintype.card I + (colours d L B).ncard ≤ (colours d L B).ncard ^ 2 + 1 := by
  classical
  let c : Word I := fun _ => (0,1)
  have g : signs c := by intro i; simp [c]
  obtain ⟨b,h⟩ := primary d L B sep g
  have t := strict d (fun r => step c b r 0) (fun r => ends g b r 0 (by simp)) h 0
    (by simp [step])
  simpa only [Fintype.card_fun,F,ZMod.card] using t

theorem half (sep : ∀ x, legal x → ∀ y, ¬ legal y → eval d L B x ≠ eval d L B y)
    (pos : 0 < Fintype.card I) :
    3 ^ Fintype.card I < (colours d L B).ncard ^ 2 := by
  have h := baseline sep
  have a : 3 ≤ 3 ^ Fintype.card I :=
    le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) pos)
  by_cases k : (colours d L B).ncard ≤ 1
  · have := Nat.pow_le_pow_left k 2
    omega
  omega

theorem ternary (m r : ℕ) (pos : 0 < m) :
    let K := ZMod 3
    let V := Fin m → K × K
    let Y := Fin r → K
    let good : Set V := {x | ∀ i, x i ≠ (1,2) ∧ x i ≠ (2,1)}
    ∀ (b : Y) (L : V →ₗ[K] Y) (B : V →ₗ[K] V →ₗ[K] Y),
      let P : V → Y := fun x => b + L x + B x x
      (∀ x ∈ good, ∀ y, y ∉ good → P x ≠ P y) →
        3 ^ m < Set.ncard (P '' good) ^ 2 := by
  intro K V Y good b L B P h
  have t := half (d := b) (L := L) (B := B) h (by simpa)
  rw [Fintype.card_fin] at t
  exact t

end Mettapedia.Combinatorics.WitnessRigidity.Tally
