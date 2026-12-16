import Mettapedia.Combinatorics.WitnessRigidity.OracleBounds

/-!
# One opposite witness gives every marginal at minimum

Assume the pivot and the empty witness are given. At minimum the
unique extension of the all-ones pivot pattern has even parity outside
the pivot. Each bit it sets occurs in half of the support. Every bit
it clears is pinned to zero.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Y B C S x y : Finset ι}
  {a i j : ι} {k : ℕ}
variable {u : ι} {U T : Finset ι}
variable {f : Finset ι → F} {z : Finset ι}

namespace Hidden

theorem Minimum.pivot (h : Minimum Y f) : Pivot (twist f) Y := by
  refine ⟨h.degree.on_complement,?_⟩
  have ht := h.top
  rw [coefficient_eq] at ht
  exact right_ne_zero_of_mul (ht ▸ pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

theorem Minimum.free (h : Minimum Y f) (j : ι) : ¬ Varies (twist f) Y j := by
  rw [varies_iff]
  have e := h.pivot.residual_bound j
  rw [weight_twist,h.weight_eq] at e
  omega

theorem Minimum.unique (h : Minimum Y f) (hx : f x ≠ 0) (hz : f z ≠ 0)
    (he : x ∩ Y = z ∩ Y) : x = z := by
  apply ext_bit (K := F)
  intro j
  exact (fixed_prediction (h.free j) (mem_cell.mpr ⟨(twist_ne ..).mpr hx,he⟩)).trans
    (fixed_prediction (h.free j) (mem_cell.mpr ⟨(twist_ne ..).mpr hz,rfl⟩)).symm

theorem Minimum.project (h : Minimum Y f) :
    (models f).image (fun x => x ∩ Y) = Y.powerset := by
  ext y
  rw [mem_image,mem_powerset]
  constructor
  · rintro ⟨x,_,rfl⟩
    exact inter_subset_right
  · intro hy
    obtain ⟨x,hx⟩ := h.pivot.nonempty hy
    obtain ⟨hh,he⟩ := mem_cell.mp hx
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,(twist_ne ..).mp hh⟩,he⟩

theorem Minimum.literal (h : Minimum Y f) (j : ι) :
    (∀ x, f x ≠ 0 → j ∉ x) ∨ ∃ a ∈ Y, ∀ x, f x ≠ 0 → (j ∈ x ↔ a ∈ x ∩ Y) := by
  obtain ⟨r,b,hr,hb⟩ := h.pivot.fixed_literal (h.free j)
  have he (x) (hx : f x ≠ 0) := hb (x ∩ Y) inter_subset_right x
    (mem_cell.mpr ⟨(twist_ne ..).mpr hx,rfl⟩)
  have hn := he ∅ (by rw [h.seed]; decide)
  have h₀ : b = false := by
    cases b <;> cases r <;> simp [flip,read,bit] at hn ⊢
  subst b
  cases r with
  | none =>
    left
    intro x hx
    simpa [flip,read,bit] using he x hx
  | some a =>
    refine Or.inr ⟨a,hr a rfl,fun x hx => ?_⟩
    have e := he x hx
    by_cases hj : j ∈ x <;> by_cases ha : a ∈ x ∩ Y <;> simp_all [flip,read,bit]

theorem Minimum.opposite (h : Minimum Y f) :
    ∃ B ⊆ Yᶜ, Even B.card ∧ f (Y ∪ B) ≠ 0 := by
  obtain ⟨x,hx,he⟩ := mem_image.mp (show Y ∈ (models f).image (fun x => x ∩ Y) by
    rw [h.project]; exact mem_powerset.mpr Subset.rfl)
  have hy : Y ⊆ x := inter_eq_right.mp he
  have hv := (mem_filter.mp hx).2
  have hc : cell (twist f) Y Y = {x} := by
    ext z
    rw [mem_cell,twist_ne,mem_singleton]
    exact ⟨fun hz => h.unique hz.1 hv (hz.2.trans he.symm),by rintro rfl; exact ⟨hv,he⟩⟩
  have ht := h.top
  rw [coefficient_eq] at ht
  have ha : face (twist f) Y ∅ = 1 :=
    mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (ht.trans (mul_one _).symm)
  have hs := h.pivot.mass_eq (Subset.rfl : Y ⊆ Y)
  rw [face_eq_sum,hc,sum_singleton,ha,mul_one,twist,(h.boolean _).resolve_left hv,mul_one,
    ← card_sdiff_add_card_eq_card hy,pow_add] at hs
  have ev : Even (x \ Y).card := by
    by_contra hn
    rw [(Nat.not_even_iff_odd.mp hn).neg_one_pow] at hs
    have e := mul_right_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (hs.trans (one_mul _).symm)
    exact (by decide : (-1:F) ≠ 1) e
  exact ⟨x \ Y,subset_compl_iff_disjoint_right.mpr sdiff_disjoint,ev,
    by rwa [union_comm,sdiff_union_of_subset hy]⟩

theorem Minimum.marginal (h : Minimum Y f) (hy : Y ⊆ x) (hx : f x ≠ 0) (j : ι) :
    onCount f j = if j ∈ x then 2^(Y.card - 1) else 0 := by
  rcases h.literal j with h₀|⟨a,ha,he⟩
  · have hh : ((models f).filter fun z => j ∈ z) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨hl,hr⟩ := mem_filter.mp hz
      exact h₀ _ (mem_filter.mp hl).2 hr
    rw [onCount,hh,card_empty,ite_eq_right (h₀ x hx)]
  · have hj : j ∈ x := (he _ hx).mpr (mem_inter.mpr ⟨hy ha,ha⟩)
    have hc : ((models f).filter (fun z => j ∈ z)).image (fun z => z ∩ Y) =
        Y.powerset.filter fun y => a ∈ y := by
      rw [← h.project,filter_image]
      congr 1
      exact filter_congr fun z hz => he z (mem_filter.mp hz).2
    have hu : Set.InjOn (fun z => z ∩ Y)
        (↑((models f).filter (fun z => j ∈ z)) : Set (Finset ι)) := by
      intro z hz u hu e
      exact h.unique (mem_filter.mp (mem_filter.mp hz).1).2
        (mem_filter.mp (mem_filter.mp hu).1).2 e
    rw [onCount,← card_image_of_injOn hu,hc,half ha,ite_eq_left hj]

end Hidden

end Mettapedia.Combinatorics.WitnessRigidity
