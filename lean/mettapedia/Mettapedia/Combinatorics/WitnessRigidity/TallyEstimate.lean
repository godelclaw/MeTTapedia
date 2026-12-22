import Mettapedia.Combinatorics.WitnessRigidity.TallyPrice

/-!
# A ternary quadratic image bound in pair coordinates

The empty set of hidden axes is always admissible. A nonempty
choice uses second-degree information invisible to the Jacobian.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Tally
open Finset Module Cross Cross.Ternary
variable {I Y T : Type*} [AddCommGroup Y] [Module F Y] [Fintype I] [Fintype T]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y} {c : Word I}

theorem estimate (m r : ℕ) :
    let K := ZMod 3
    let V := Fin m → K × K
    let Y := Fin r → K
    let good : Set V := {x | ∀ i, x i ≠ (1,2) ∧ x i ≠ (2,1)}
    ∀ (b : Y) (L : V →ₗ[K] Y) (B : V →ₗ[K] V →ₗ[K] Y),
      let P : V → Y := fun x => b + L x + B x x
      (∀ x ∈ good, ∀ y, y ∉ good → P x ≠ P y) →
      ∀ c : V, (∀ i, (c i).1 + (c i).2 ≠ 0) →
      ∀ (H : Finset (Fin m)) (w : Fin m → Bool),
        let J := L + B c + B.flip c
        let v : Fin m → V := fun i => Pi.single i (if w i then c i else (1,-1))
        (∀ i ∈ H, J (v i) = 0) →
        (∀ i ∈ H, ∀ j ∈ H, i ≠ j → B (v i) (v j) + B (v j) (v i) = 0) →
        LinearIndependent K (fun i : ↥H => B (v i) (v i)) →
        let N := (P '' good).ncard
        let a := finrank K J.range
        let k := H.card
        let W := 3^(2*m-a-k) * 4^k * 5^(a-m)
        m ≤ a ∧ a+k ≤ 2*m ∧ W ≤ N^2 ∧ W+N ≤ N^2+2^k ∧ (4^m ≤ W → 2^m ≤ N) := by
  intro K V Y good b L B P sep c g H w J v h o u N a k W
  obtain ⟨s,D,l,e⟩ := basis (d := b) (L := L) (B := B) (c := c) sep g
  have ds := (unused (H := H) (w := w) l h).2
  have limit := card_le_univ (D ∪ H)
  rw [card_union_of_disjoint ds,Fintype.card_fin] at limit
  change a = Fintype.card (Fin m) + D.card at e
  rw [Fintype.card_fin] at e
  have q : W ≤ N^2 ∧ W+N ≤ N^2+2^k := by
    have p := with_squares (d := b) (L := L) (B := B) (c := c) sep g H w h o u
    change credit (Fintype.card (Fin m)) a k ≤ N^2 ∧
      credit (Fintype.card (Fin m)) a k + N ≤ N^2+2^k at p
    have eq : credit m a k = W := by
      unfold credit W
      rw [show m-(a-m)-k = 2*m-a-k by omega]
      ac_rfl
    rwa [Fintype.card_fin,eq] at p
  refine ⟨by omega,by dsimp [k]; omega,q.1,q.2,fun t => ?_⟩
  have p := t.trans q.1
  rw [show (4 : ℕ) = 2 ^ 2 by decide,← pow_mul,mul_comm,pow_mul] at p
  by_contra! n
  exact p.not_gt (Nat.pow_lt_pow_left n (by decide))

end Mettapedia.Combinatorics.WitnessRigidity.Tally
