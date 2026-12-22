import Mettapedia.Combinatorics.WitnessRigidity.TurnClash

/-!
# Minimum rank and vanishing mixed vertical terms imply the sharp bound
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Turn
open Finset Module Cross Cross.Ternary
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
variable {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {c : Word I} {i j k : I}

def diagonal (B : Word I →ₗ[F] Word I →ₗ[F] Y) := ∀ i, isolated B i

variable [Fintype I]

theorem Test.cover (p : Test d L B) (s : signs c) (l : Link (D L B c) i j) :
    (∃ k, k ≠ i ∧ crossTerm B (upright i) (upright k) ≠ 0) ∨
    (∃ k, k ≠ j ∧ crossTerm B (upright j) (upright k) ≠ 0) := by
  by_contra! h
  exact p.no_link s h.1 h.2 l

theorem Test.quiet (p : Test d L B) (q : diagonal B) : Ternary.quiet L B := by
  intro c s i
  by_contra! e
  obtain ⟨j,l⟩ := (p.pattern s).match_of_both i e.1 e.2
  exact p.no_link s (q i) (q j) l

theorem Test.rigidity (p : Test d L B) :
    diagonal B ↔ ∀ i j, i ≠ j → ∀ a b, crossTerm B (axis i a) (axis j b) = 0 := by
  refine ⟨fun q _ _ n => axes p.sep (p.quiet q) n,fun h i j n => ?_⟩
  exact h i j n.symm false false

theorem Test.sharp (p : Test d L B) (q : diagonal B) :
    2 ^ Fintype.card I ≤ (eval d L B '' {x | legal x}).ncard :=
  Ternary.sharp p.sep (p.quiet q)

theorem obstruction (sep : ∀ x, legal x → ∀ y, ¬ legal y → eval d L B x ≠ eval d L B y)
    (few : (eval d L B '' {x | legal x}).ncard < 2 ^ Fintype.card I) :
    (∃ c, signs c ∧ Fintype.card I < finrank F (jacobian L B c).range) ∨
    (∃ c, signs c ∧ ∃ i j, Link (D L B c) i j ∧
      ∃ k, k ≠ i ∧ crossTerm B (upright i) (upright k) ≠ 0) := by
  by_cases r : ∀ c, signs c → finrank F (jacobian L B c).range ≤ Fintype.card I
  swap
  · push Not at r
    exact Or.inl r
  let p : Test d L B := ⟨sep,r⟩
  have n : ¬Ternary.quiet L B := fun h => (Ternary.sharp sep h).not_gt few
  unfold Ternary.quiet at n
  push Not at n
  obtain ⟨c,s,i,a,b⟩ := n
  obtain ⟨j,l⟩ := (p.pattern s).match_of_both i a b
  right
  refine ⟨c,s,?_⟩
  rcases p.cover s l with h|h
  · exact ⟨i,j,l,h⟩
  · exact ⟨j,i,l.symm,h⟩

theorem ternary (m r : ℕ) (small : r ≤ m) :
    let K := ZMod 3
    let V := Fin m → K × K
    let Z := Fin r → K
    let G : Set V := {x | ∀ i, x i ≠ (1,2) ∧ x i ≠ (2,1)}
    let v : Fin m → V := fun i => Pi.single i (1,-1)
    ∀ (b : Z) (L : V →ₗ[K] Z) (B : V →ₗ[K] V →ₗ[K] Z),
      let P := fun x => b + L x + B x x
      (∀ i j, i ≠ j → B (v i) (v j) + B (v j) (v i) = 0) →
      (∀ x ∈ G, ∀ y, y ∉ G → P x ≠ P y) →
        2 ^ m ≤ (P '' G).ncard := by
  intro K V Z G v b L B P q sep
  have h : Test b L B := by
    refine ⟨sep,fun c _ => ?_⟩
    exact (Submodule.finrank_le _).trans (by
      change finrank F (Fin r → F) ≤ _
      simpa [finrank_pi] using small)
  have w := h.sharp (fun i j n => q i j n.symm)
  rw [Fintype.card_fin] at w
  exact w

end Mettapedia.Combinatorics.WitnessRigidity.Turn
