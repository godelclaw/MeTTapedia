import Mettapedia.Combinatorics.WitnessRigidity.DetachBound
import Mettapedia.Combinatorics.WitnessRigidity.TurnSharp

/-!
# The sharp ternary question reduces to maps with two active columns at every site

A different centre can be used at each site. A sign centre is one at
which all letter sums are nonzero. No bound on derivative rank is needed
for the reduction or the residual estimate.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Detach
open scoped Classical Pointwise
open Module Cross Cross.Ternary SumFactor
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y} {i j : I}
variable [Fintype I]

open Finset

def inactive (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y) :=
  univ.filter (fun i => quietAt L B i)

theorem inactive_iff : i ∈ inactive L B ↔ quietAt L B i := by
  simp [inactive]

theorem reduced (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y) :
    let S := inactive L B
    let l := L.comp (pad S)
    let b := B.compl₁₂ (pad S) (pad S)
    (∀ x, legal x → ∀ y, ¬legal y → eval d l b x ≠ eval d l b y) ∧
    (∀ j, ∃ c, signs c ∧ vertical (jacobian l b c) j ≠ 0 ∧ radial (jacobian l b c) c j ≠ 0) ∧
    (eval d L B '' {x | legal x}).ncard = 2 ^ (S.card + (flats B S).card) *
      (eval d l b '' {x | legal x}).ncard := by
  intro S l b
  have q : ∀ i ∈ S, quietAt L B i := fun _ h => inactive_iff.mp h
  refine ⟨short_sep sep S,?_,by rw [many sep S q,short_values]⟩
  intro j
  have h : ¬quietAt l b j := fun t => j.property (inactive_iff.mpr (lift sep q j t))
  unfold quietAt at h
  push Not at h
  exact h

theorem counterexample (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y)
    (few : (eval d L B '' {x | legal x}).ncard < 2 ^ Fintype.card I) :
    let S := inactive L B
    let n := Fintype.card (Rest S)
    let l := L.comp (pad S)
    let b := B.compl₁₂ (pad S) (pad S)
    13 * (flats B S).card < n ∧ 2 ^ (flats B S).card *
      (eval d l b '' {x | legal x}).ncard < 2 ^ n := by
  intro S n l b
  have k : S.card + n = Fintype.card I := by
    unfold n
    rw [size,Nat.add_sub_of_le (card_le_univ S)]
  constructor
  · unfold n
    rw [size]
    exact lt_of_not_ge (fun e => few.not_ge (sharp sep S (fun _ m => inactive_iff.mp m) e))
  have a : (eval d L B '' {x | legal x}).ncard = 2 ^ (S.card + (flats B S).card) *
      (eval d l b '' {x | legal x}).ncard := (reduced sep).2.2
  rw [a,pow_add,mul_assoc,← k,pow_add] at few
  exact lt_of_mul_lt_mul_left few (by positivity)

theorem diagonal (p : Turn.Test d L B) (h : Turn.diagonal B) :
    (eval d L B '' {x | legal x}).ncard =
      2 ^ (Fintype.card I + (flats B Finset.univ).card) :=
  exact_count p.sep (p.quiet h)

theorem ternary (m r : ℕ) :
    let K := ZMod 3
    let V := Fin m → K × K
    let Y := Fin r → K
    let good : Set V := {x | ∀ i, x i ≠ (1,2) ∧ x i ≠ (2,1)}
    ∀ (d : Y) (L : V →ₗ[K] Y) (B : V →ₗ[K] V →ₗ[K] Y),
      let P := fun x => d + L x + B x x
      (∀ x ∈ good, ∀ y, y ∉ good → P x ≠ P y) →
      ∀ S : Finset (Fin m), (∀ i ∈ S, quietAt L B i) →
        let h := (flats B S).card
        let R := (P '' {x | x ∈ good ∧ ∀ i ∈ S, x i = 0}).ncard
        (P '' good).ncard = 2 ^ (S.card + h) * R ∧ 3^(41*(m-S.card)) ≤ R^70 ∧
        (m-S.card ≤ 13*h → 2^m ≤ (P '' good).ncard) := by
  intro K V Y good d L B P sep S q h R
  have t : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y := sep
  have u := (residual t S).2
  have v := sharp t S q
  rw [Fintype.card_fin] at u v
  exact ⟨many t S q,u,v⟩

end Mettapedia.Combinatorics.WitnessRigidity.Detach
