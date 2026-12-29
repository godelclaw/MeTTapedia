import Mettapedia.Combinatorics.WitnessRigidity.LabelSpread

/-!
# Two independent binary partitions make a single crowded cell unlikely
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {Ω Ξ Y L : Type*} [Fintype Ω] {p : Ω → Y → Fin 2} {S : Finset Y}

def cross (p : Ω → Y → Fin 2) (z : Ω × Ω) (y : Y) := (p z.1 y,p z.2 y)

omit [Fintype Ω] in
theorem two_sides {X : Type*} [Fintype X] (π : X → Fin 2)
    {A : Finset X} {r : Fin 2 → ℕ} {u : X → ℕ} {s : ℕ}
    (h : ∀ i, s ≤ 4 * r i)
    (hu : ∀ i, r i = ∑ j ∈ univ.filter (fun j => π j = i), u j)
    (hc : ∀ i, (univ.filter (fun j => π j = i)).card = 2)
    (ha : ∀ j, s ≤ 8 * u j → j ∈ A) :
    2 ≤ A.card := by
  have he : (univ : Finset (Fin 2)) ⊆ A.image π := by
    intro i _
    by_contra hb
    let B := univ.filter (fun j => π j = i)
    have ht (j : X) (hj : j ∈ B) : 8 * u j < s :=
      lt_of_not_ge (fun h => hb (mem_image.mpr ⟨j,ha j h,(mem_filter.mp hj).2⟩))
    have hh := sum_lt_sum_of_nonempty (show B.Nonempty from card_pos.mp
      (show 0 < B.card by unfold B;rw [hc];decide)) ht
    unfold B at hh
    rw [← mul_sum,← hu,sum_const,hc,smul_eq_mul] at hh
    have := h i
    omega
  simpa using (card_le_card he).trans card_image_le

omit [Fintype Ω] in
theorem heavy_cross (z : Ω × Ω) (hs : (heavy (cross p) S z).card < 2) :
    0 < (small p S z.1).card ∧ 0 < (small p S z.2).card := by
  have he (f : Fin 2 × Fin 2 → Fin 2) (w : Ω) (hf : ∀ y, f (cross p z y) = p w y)
      (hc : ∀ i, (univ.filter (fun j => f j = i)).card = 2) : 0 < (small p S w).card := by
    by_contra! hz
    have h (i : Fin 2) : S.card ≤ 4 * hits p S i w := by
      have hh : i ∉ small p S w := by rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hz)];simp
      simpa [small] using hh
    apply not_le_of_gt hs
    refine two_sides f (u := fun j => hits (cross p) S j z) h ?_ hc ?_
    · intro i
      unfold hits
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : p w y = i
      · rw [tick_true hy,eq_comm,sum_eq_single (cross p z y)]
        · simp
        · intro b _ hb
          exact tick_false (Ne.symm hb)
        · simp [hf,hy]
      rw [tick_false hy,eq_comm]
      refine sum_eq_zero fun b hb => tick_false (fun he => ?_)
      exact hy ((hf y).symm.trans ((congrArg f he).trans (mem_filter.mp hb).2))
    · intro j hj
      simpa [heavy_iff] using hj
  exact ⟨he Prod.fst z.1 (fun _ => rfl) (by intro i; fin_cases i <;> decide),
    he Prod.snd z.2 (fun _ => rfl) (by intro i;fin_cases i <;> decide)⟩

theorem Collisions.cross_scarce (hp : Collisions p) (S : Finset Y) :
    S.card ^ 2 * (∑ z, tick ((heavy (cross p) S z).card < 2)) ≤
      256 * Fintype.card (Ω × Ω) := by
  have he (z : Ω × Ω) : tick ((heavy (cross p) S z).card < 2) ≤
      (small p S z.1).card * (small p S z.2).card := by
    by_cases h : (heavy (cross p) S z).card < 2
    · obtain ⟨hl,hr⟩ := heavy_cross z h
      rw [tick_true h]
      exact Nat.mul_pos hl hr
    simp [h]
  apply le_trans (Nat.mul_le_mul_left _ (sum_le_sum (s := univ) (fun z _ => he z)))
  rw [Fintype.sum_prod_type,Fintype.card_prod]
  simp_rw [← mul_sum,← sum_mul]
  have hh := hp.thin S
  rw [Fintype.card_fin] at hh
  nlinarith only [Nat.pow_le_pow_left hh 2]

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
