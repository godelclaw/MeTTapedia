import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphPower

/-!
# A signed expansion that bounds every color class
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
open Finset CrossRead
open scoped Classical

noncomputable section

open scoped BigOperators

variable {Y M A K : Type*} [Fintype M] {R : Y → Y → Prop}
variable {c : M → ℤ} {u : M → Y → ℤ} {o : M} {D : ℤ}

def form (c : M → ℤ) (u : M → Y → ℤ) (y z : Y) :=
  ∑ m, c m * u m y * u m z

structure Certificate (R : Y → Y → Prop) (c : M → ℤ) (u : M → Y → ℤ) (o : M) (D : ℤ) :
    Prop where
  nonnegative : ∀ m, 0 ≤ c m
  one : ∀ y, u o y = 1
  diagonal : ∀ y, form c u y y = D
  supported : ∀ y z, ¬ R y z → form c u y z = 0

theorem energy (c : M → ℤ) (u : M → Y → ℤ) (S : Finset Y) :
    ∑ y ∈ S, ∑ z ∈ S, form c u y z =
      ∑ m, c m * (∑ y ∈ S, u m y) ^ 2 := by
  unfold form
  simp_rw [show ∀ y, (∑ z ∈ S, ∑ m, c m * u m y * u m z) =
    ∑ m, ∑ z ∈ S, c m * u m y * u m z from fun _ => sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  simp_rw [← mul_sum,← sum_mul,← mul_sum]
  ring

theorem Certificate.independent [Nonempty Y] (h : Certificate R c u o D) (S : Finset Y)
    (hi : ∀ y ∈ S, ∀ z ∈ S, R y z → y = z) :
    c o * S.card ≤ D := by
  have hd : (∑ y ∈ S, ∑ z ∈ S, form c u y z) = (S.card : ℤ) * D := by
    have hh : ∀ y ∈ S, (∑ z ∈ S, form c u y z) = D := by
      intro y hy
      rw [sum_eq_single_of_mem y hy (fun z hz hne =>
        h.supported _ _ (fun hr => hne (hi _ hy _ hz hr).symm))]
      exact h.diagonal _
    rw [sum_congr rfl hh,sum_const,nsmul_eq_mul]
  rw [energy] at hd
  have hb : c o * (∑ y ∈ S, u o y)^2 ≤ ∑ m, c m * (∑ y ∈ S, u m y)^2 :=
    single_le_sum (f := fun m => c m * (∑ y ∈ S, u m y)^2)
      (fun m _ => mul_nonneg (h.nonnegative m) (sq_nonneg _)) (mem_univ _)
  rw [hd] at hb
  simp only [h.one,sum_const,nsmul_eq_mul,mul_one] at hb
  by_cases hn : S.Nonempty
  · have hp : (0 : ℤ) < S.card := by exact_mod_cast card_pos.mpr hn
    exact le_of_mul_le_mul_left (by nlinarith only [hb] : (S.card : ℤ) * (c o * S.card) ≤
      S.card * D) hp
  obtain rfl := not_nonempty_iff_eq_empty.mp hn
  simp
  obtain ⟨y⟩ := ‹Nonempty Y›
  rw [← h.diagonal y,form]
  exact sum_nonneg (fun m _ => by rw [mul_assoc,← sq];exact mul_nonneg (h.nonnegative _) (sq_nonneg _))

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
