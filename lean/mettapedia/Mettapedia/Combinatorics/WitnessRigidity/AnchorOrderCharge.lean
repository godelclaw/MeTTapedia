import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderCapacity
import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderRoles

/-!
# A check for adding costs on a shared pairing of positions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Pairing

variable {I H P K U V W X Y : Type*} {n a b : ℕ}

abbrev Left (r : I → Option Bool) := Slot r (some false)
abbrev Right (r : I → Option Bool) := Slot r (some true)
abbrev Rest (r : I → Option Bool) := Slot r none

variable {r : I → Option Bool} {c : X → X → ℝ} {x y : I → X}

theorem agrees (e : Left r ≃ Right r) (hr : ∀ i : Rest r, x i = y i)
    (hp : ∀ i : Left r, x i = y i ∧ x (e i) = y (e i)) : x = y := by
  funext i
  cases h : r i with
  | none => exact hr ⟨i,h⟩
  | some b =>
    cases b
    · exact (hp ⟨i,h⟩).1
    obtain ⟨a,ha⟩ := e.surjective ⟨i,h⟩
    have hh := (hp a).2
    rw [ha] at hh
    exact hh

variable [Fintype I]

theorem split_sum {Z : Type*} [AddCommMonoid Z] (r : I → Option Bool) (p : I → Z) :
    ∑ i, p i = (∑ i : Rest r, p i) + ((∑ i : Left r, p i) + ∑ i : Right r, p i) := by
  rw [← Fintype.sum_fiberwise r p,Fintype.sum_option,Fintype.sum_bool]
  exact congrArg (_ + ·) (add_comm _ _)

theorem sizes (e : Left r ≃ Right r) :
    Fintype.card I = Fintype.card (Rest r) + 2 * Fintype.card (Left r) := by
  simpa only [sum_const,card_univ,smul_eq_mul,mul_one,two_mul,← Fintype.card_congr e] using
    split_sum r (fun _ => (1:ℕ))

theorem join (e : Left r ≃ Right r) (hc : Normal c) (hr : ∀ i : Rest r, x i = y i)
    (hp : ∀ i : Left r, x i = y i ∧ x (e i) = y (e i) ∨
      0 < c (x i) (y i) + c (x (e i)) (y (e i))) (hl : bill c x y ≤ 0) : x = y := by
  let p (i : I) := c (x i) (y i)
  have he : (∑ i : Rest r, p i) = 0 := sum_eq_zero fun i _ => by
    change c (x i) (y i) = 0
    rw [hr i,hc]
  change ∑ i, p i ≤ 0 at hl
  rw [split_sum r p,he,zero_add,← e.sum_comp (fun j => p j.val),← sum_add_distrib] at hl
  have hh (i : Left r) (_ : i ∈ univ) : 0 ≤ p i + p (e i) := by
    rcases hp i with h|h
    · simp [p,h.1,h.2,hc _]
    exact h.le
  apply agrees e hr
  intro i
  exact (hp i).resolve_right (fun h => hl.not_gt (sum_pos' hh ⟨i,mem_univ _,h⟩))

end Pairing
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
