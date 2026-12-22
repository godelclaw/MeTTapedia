import Mettapedia.Combinatorics.WitnessRigidity.RadoQuota

/-!
# Transitive label systems, with independent symmetries and quotas
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Rado
open scoped Classical
open Finset Module
variable {I J : Type*} {K : Type*} [Field K] {V : J → Type*}
  [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
  [∀ j, FiniteDimensional K (V j)] [Fintype J]

variable [Fintype I] [DecidableEq J] {A : ∀ j, I → Set (V j)}
  {q : J → ℕ}

theorem symmetric_iff (h : ∀ j, Symmetric K (A j)) :
    Fits K A q ↔ Fintype.card I ≤ ∑ j, min (q j) (size K (A j) univ) := by
  rw [fits_iff]
  refine ⟨fun a => by simpa using a univ, fun u s => ?_⟩
  rcases s.eq_empty_or_nonempty with z|⟨i,_⟩
  · simp [z]
  have pos := Fintype.card_pos_iff.mpr ⟨i⟩
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [mul_comm _ (#s)]
  refine (Nat.mul_le_mul_left s.card u).trans ?_
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro j _
  rcases le_total (q j) (size K (A j) s) with a|a
  · rw [min_eq_left a]
    exact Nat.mul_le_mul (card_le_univ s) (min_le_left _ _)
  rw [min_eq_right a]
  exact (Nat.mul_le_mul_left _ (min_le_right _ _)).trans ((h j).density s)

/-- Quotas adding up to the number of items are attained individually. -/
theorem prescribed (h : ∀ j, Symmetric K (A j))
    (cap : ∀ j, q j ≤ size K (A j) univ)
    (total : ∑ j, q j = Fintype.card I) :
    ∃ c : I → J, Assign K A c ∧ ∀ j, Fintype.card (Fiber c j) = q j := by
  have r : Fits K A q := (symmetric_iff h).mpr (by simp_rw [fun j => min_eq_left (cap j)]; exact total.ge)
  obtain ⟨c,a,b⟩ := r
  refine ⟨c,a,fun j => le_antisymm (b j) ?_⟩
  by_contra! p
  have strict := sum_lt_sum (s := univ) (fun j _ => b j) ⟨j,mem_univ _,p⟩
  have eq := card_eq_sum_card_fiberwise
    (show Set.MapsTo c (↑(univ : Finset I)) (↑(univ : Finset J)) from fun _ _ => mem_univ _)
  rw [card_univ] at eq
  simp only [Fiber,Fintype.card_subtype] at strict
  rw [← eq,total] at strict
  exact lt_irrefl _ strict

end Mettapedia.Combinatorics.WitnessRigidity.Rado
