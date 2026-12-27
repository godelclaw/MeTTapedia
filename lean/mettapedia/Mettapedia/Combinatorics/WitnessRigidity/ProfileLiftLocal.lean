import Mettapedia.Combinatorics.WitnessRigidity.ProfileLiftWeights

/-!
# Checking both growth and contraction on the base alone
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProfileLift
open Finset DynamicCover Profile ColourBias TreeBias BranchCount
open scoped Classical

variable {A R : Type} {n m : ℕ}

namespace Base

variable [DecidableEq A] {S : Base A} {p q : A → Colour → ℝ} {a B γ C : ℝ}

structure Local (S : Base A) (p q : A → Colour → ℝ) (a B γ C : ℝ) : Prop where
  pos : 0 ≤ a
  base : 1 ≤ B
  decay : 0 ≤ γ
  small : ∀ x, ∀ i ∈ S.ports x, 1 ≤ p x i
  start : ∀ x, S.bill p x (S.ports x) ≤ a*B
  grow : ∀ x, ∀ i ∈ S.ports x, S.due p x i ≤ a*p x i
  large : ∀ x, ∀ i ∈ S.ports x, 1 ≤ q x i ∧ q x i ≤ C
  pay : ∀ x, ∀ i ∈ S.ports x, S.due q x i ≤ γ*q x i ∨
    ∃ j, (S.ports x).erase i = {j} ∧ S.due q (S.step x j) j ≤ 3*(γ*q x i)

variable (T : Tree R (n+2)) (h : Local S p q a B γ C)
include h

theorem Local.growth : Growth (S.lift T) (S.weight T p) a B where
  pos := h.pos
  base := h.base
  min y x e := by
    obtain ⟨i,hi,rfl⟩ := (S.member T).mp e
    rw [S.weight_in]
    exact h.small _ _ hi
  start x := (S.total T p x).trans_le (h.start x.1)
  step y x e := by
    obtain ⟨i,hi,rfl⟩ := (S.member T).mp e
    rw [S.forward,S.weight_in]
    exact h.grow _ _ hi

theorem Local.cap (y x : A × R) (e : y ∈ (S.lift T).adj x) : S.weight T q y x ≤ C := by
  obtain ⟨i,hi,rfl⟩ := (S.member T).mp e
  rw [S.weight_in]
  exact (h.large _ _ hi).2

theorem Local.contract : Contract (S.lift T) (S.weight T q) γ where
  pos := h.decay
  base y x e := by
    obtain ⟨i,hi,rfl⟩ := (S.member T).mp e
    rw [S.weight_in]
    exact (h.large _ _ hi).1
  pay y x e := by
    obtain ⟨i,hi,rfl⟩ := (S.member T).mp e
    rw [S.forward,S.weight_in]
    rcases h.pay _ _ hi with ok | ⟨j,single,ok⟩
    · exact Or.inl ok
    right
    refine ⟨S.hop T x j,?_,?_⟩
    · rw [S.following,single,image_singleton]
    rw [S.beyond]
    exact ok

end Base

end Mettapedia.Combinatorics.WitnessRigidity.ProfileLift
