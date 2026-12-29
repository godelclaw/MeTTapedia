import Mettapedia.Combinatorics.WitnessRigidity.ServicePower

/-!
# Each positive level is witnessed on an incident pair
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}
variable {r : X → ℚ} {w : Z → ℚ}

theorem Profile.minimum (h : Profile d s r w) (x : X) :
    ∃ z, d x ≤ s z ∧ w z = r x := by
  by_contra! hh
  have hc : access d s (insert x (high r (r x))) ⊆ high w (r x) := by
    intro z hz
    obtain ⟨i,hi,he⟩ := mem_access.mp hz
    rcases mem_insert.mp hi with rfl|ht
    · exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (h.order _ _ he) (hh z he).symm⟩
    exact h.restrict _ (mem_access.mpr ⟨i,ht,he⟩)
  have hl := (h.cover _).trans (sum_le_sum_of_subset_of_nonneg hc
    (fun z _ _ => h.nonneg z))
  rw [← h.tail,card_insert_of_notMem (by simp [high]),Nat.cast_add,Nat.cast_one] at hl
  linarith

theorem Profile.used (h : Profile d s r w) (z : Z) :
    0 < w z ↔ ∃ x, d x ≤ s z := by
  constructor
  · intro hp
    have hz : z ∈ high w 0 := mem_filter.mpr ⟨mem_univ _,hp⟩
    rw [← h.high_offers _ le_rfl] at hz
    obtain ⟨x,_,hx⟩ := mem_access.mp hz
    exact ⟨x,hx⟩
  rintro ⟨x,he⟩
  exact (h.positive x).trans_le (h.order x z he)

theorem Profile.incoming (h : Profile d s r w) (z : Z) (hp : 0 < w z) :
    ∃ x, d x ≤ s z ∧ r x = w z := by
  obtain ⟨i,hi⟩ := (h.used z).mp hp
  let c := univ.filter (fun x => d x ≤ s z)
  have hi' : i ∈ c := mem_filter.mpr ⟨mem_univ _,hi⟩
  obtain ⟨x,hx,hm⟩ := c.exists_max_image r ⟨i,hi'⟩
  have he := (mem_filter.mp hx).2
  refine ⟨x,he,le_antisymm (h.order _ _ he) ?_⟩
  by_contra! hn
  have hz : z ∈ high w (r x) := mem_filter.mpr ⟨mem_univ _,hn⟩
  rw [← h.high_offers _ (h.positive _).le] at hz
  obtain ⟨y,hy,hyz⟩ := mem_access.mp hz
  exact (mem_filter.mp hy).2.not_ge (hm _ (mem_filter.mpr ⟨mem_univ _,hyz⟩))

theorem Profile.total (h : Profile d s r w) : ∑ z, w z = (Fintype.card X : ℚ) := by
  simpa using (h.balance (fun _ => 1)).symm

theorem Profile.above_mean (h : Profile d s r w) {H : ℚ} (hm : ∀ z, w z ≤ H)
    {z : Z} (hz : w z < H) : (Fintype.card X : ℚ) < Fintype.card Z * H := by
  have hl : ∑ z, w z < ∑ _ : Z, H :=
    sum_lt_sum (fun z _ => hm z) ⟨z,mem_univ _,hz⟩
  rwa [h.total,sum_const,nsmul_eq_mul,card_univ] at hl

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
