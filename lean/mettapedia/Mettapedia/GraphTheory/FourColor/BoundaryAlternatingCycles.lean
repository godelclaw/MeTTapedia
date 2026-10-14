import Mettapedia.GraphTheory.Hypermap.Euler
import Mettapedia.GraphTheory.FourColor.GoertzelV24OrbitCountCongr

/-! # Cycle counts when two boundary returns are sewn

A sewn boundary walk alternates between the two sides. Its cycles are
exactly the cycles of the two-return composite on one side. If one
return is a single cycle, Euler's inequality bounds the sum of the
other return's cycles and the sewn cycles.
-/

namespace Mettapedia.GraphTheory.FourColor.BoundaryAlternatingCycles

open Equiv Equiv.Perm
open GoertzelV24PermutationOrbitSurgery GoertzelV24WordReachability

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A]

def alternating (left right : Perm A) : Perm (A ⊕ A) :=
  Equiv.sumCongr left right * Equiv.sumComm A A

def collapse (right : Perm A) : A ⊕ A → A
  | .inl x => right x
  | .inr x => x

private theorem collapse_step (left right : Perm A) (x : A ⊕ A) :
    (right * left).SameCycle (collapse right x)
      (collapse right (alternating left right x)) := by
  rcases x with x | x
  · exact SameCycle.refl _ _
  · exact ⟨1, by simp [collapse, alternating, Perm.mul_apply]⟩

theorem collapse_sameCycle (left right : Perm A) {x y : A ⊕ A}
    (h : (alternating left right).SameCycle x y) :
    (right * left).SameCycle (collapse right x) (collapse right y) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => simpa using SameCycle.refl (right * left) (collapse right x)
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ih.trans (collapse_step left right _)

private theorem double_pow (left right : Perm A) (x : A) (n : ℕ) :
    (alternating left right ^ (2 * n)) (.inr x) =
      .inr (((right * left) ^ n) x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, pow_add, Perm.mul_apply]
    change (alternating left right ^ (2 * n)) (.inr ((right * left) x)) = _
    rw [ih]
    rw [pow_succ]
    rfl

theorem lift_sameCycle (left right : Perm A) {x y : A}
    (h : (right * left).SameCycle x y) :
    (alternating left right).SameCycle (.inr x) (.inr y) := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  refine ⟨(2 * n : ℕ), ?_⟩
  rw [zpow_natCast]
  rw [double_pow, hn]

private theorem to_collapse (left right : Perm A) (x : A ⊕ A) :
    (alternating left right).SameCycle x (.inr (collapse right x)) := by
  rcases x with x | x
  · exact ⟨1, by simp [alternating, collapse, Perm.mul_apply]⟩
  · exact SameCycle.refl _ _

theorem sameCycle_iff (left right : Perm A) (x y : A ⊕ A) :
    (alternating left right).SameCycle x y ↔
      (right * left).SameCycle (collapse right x) (collapse right y) := by
  constructor
  · exact collapse_sameCycle left right
  · intro h
    exact (to_collapse left right x).trans
      ((lift_sameCycle left right h).trans (to_collapse left right y).symm)

def orbitEquiv (left right : Perm A) :
    Quotient (SameCycle.setoid (alternating left right)) ≃
      Quotient (SameCycle.setoid (right * left)) :=
  Equiv.ofBijective
    (Quotient.map (collapse right) (fun _ _ => collapse_sameCycle left right)) (by
      constructor
      · intro x y
        obtain ⟨x, rfl⟩ := Quotient.exists_rep x
        obtain ⟨y, rfl⟩ := Quotient.exists_rep y
        intro same
        exact Quotient.sound ((sameCycle_iff left right x y).mpr (Quotient.exact same))
      · intro y
        obtain ⟨y, rfl⟩ := Quotient.exists_rep y
        exact ⟨Quotient.mk _ (.inr y), rfl⟩)

theorem orbit_count (left right : Perm A) :
    orbitCount (alternating left right) = orbitCount (right * left) :=
  Fintype.card_congr (orbitEquiv left right)

/-- A transitive boundary return has one cycle. -/
theorem orbit_count_one [Nonempty A] (p : Perm A)
    (h : ∀ x y, p.SameCycle x y) : orbitCount p = 1 := by
  unfold orbitCount
  rw [Fintype.card_eq_one_iff]
  refine ⟨Quotient.mk _ (Classical.choice ‹Nonempty A›), ?_⟩
  intro x
  obtain ⟨x, rfl⟩ := Quotient.exists_rep x
  exact Quotient.sound (h _ _)

/-- When one side has a single boundary cycle, no planarity assumption
is needed for this upper bound on the two remaining cycle counts. -/
theorem cycle_sum_bound [Nonempty A] (left right : Perm A)
    (h : ∀ x y, right.SameCycle x y) :
    orbitCount left + orbitCount (right * left) ≤ Fintype.card A + 1 := by
  let H : Mettapedia.GraphTheory.Hypermap A :=
    { edge := left, node := (right * left)⁻¹, face := right,
      cancel3 := fun x => (right * left).symm_apply_apply x }
  have connected : wordOrbitCount [H.edge, H.node, H.face] = 1 := by
    unfold wordOrbitCount
    rw [Fintype.card_eq_one_iff]
    refine ⟨Quotient.mk _ (Classical.choice ‹Nonempty A›), ?_⟩
    intro x
    obtain ⟨x, rfl⟩ := Quotient.exists_rep x
    apply Quotient.sound
    obtain ⟨n, hn⟩ := (h x (Classical.choice ‹Nonempty A›)).exists_nat_pow_eq
    exact hn ▸ wordReachable_pow (L := [H.edge, H.node, H.face])
      (by simp [H]) x n
  have bound := Mettapedia.GraphTheory.Hypermap.eulerLhs_le_eulerRhs H
  have cycles := orbit_count_one right h
  simp only [Mettapedia.GraphTheory.Hypermap.eulerLhs,
    Mettapedia.GraphTheory.Hypermap.eulerRhs, H,
    Mettapedia.GraphTheory.Hypermap.orbitCount_inv, connected, cycles] at bound
  omega

end
end Mettapedia.GraphTheory.FourColor.BoundaryAlternatingCycles
