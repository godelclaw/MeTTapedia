import Mettapedia.Combinatorics.WitnessRigidity.ServiceRepair

/-!
# A price profile describing the deficiency at every capacity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}
variable {r : X → ℚ} {w : Z → ℚ}

/-- A request may only see offers with at least its price. Offer prices
cover every neighborhood inequality, with exact balance at each level. -/
structure Profile (d : X → Y) (s : Z → Y) (r : X → ℚ) (w : Z → ℚ) : Prop where
  positive : ∀ x, 0 < r x
  nonneg : ∀ z, 0 ≤ w z
  order : ∀ x z, d x ≤ s z → r x ≤ w z
  cover : ∀ u : Finset X, (u.card : ℚ) ≤ ∑ z ∈ access d s u, w z
  balance : ∀ f : ℚ → ℚ, (∑ x, f (r x)) = ∑ z, w z * f (w z)

def loss (d : X → Y) (s : Z → Y) (k : ℚ) (u : Finset X) :=
  (u.card : ℚ) - k*(access d s u).card

def excess (w : Z → ℚ) (k : ℚ) := ∑ z, max (w z - k) 0

def high (r : X → ℚ) (k : ℚ) := univ.filter (fun x => k < r x)

theorem Profile.upper (h : Profile d s r w) (k : ℚ) (u : Finset X) :
    loss d s k u ≤ excess w k := by
  calc
    _ ≤ (∑ z ∈ access d s u, w z) - k*(access d s u).card :=
      sub_le_sub (h.cover u) le_rfl
    _ = ∑ z ∈ access d s u, (w z-k) := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm k]
    _ ≤ ∑ z ∈ access d s u, max (w z-k) 0 :=
      sum_le_sum fun _ _ => le_max_left _ _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => le_max_right _ _

theorem Profile.tail (h : Profile d s r w) (k : ℚ) :
    ((high r k).card : ℚ) = ∑ z ∈ high w k, w z := by
  have he := h.balance (fun a => if k < a then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,sum_const,nsmul_eq_mul] at he
  simpa only [high,mul_one] using he

theorem Profile.restrict (h : Profile d s r w) (k : ℚ) :
    access d s (high r k) ⊆ high w k := by
  intro z hz
  obtain ⟨x,hx,he⟩ := mem_access.mp hz
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans_le (h.order x z he)⟩

theorem excess_tail (w : Z → ℚ) (k : ℚ) :
    excess w k = (∑ z ∈ high w k, w z) - k*(high w k).card := by
  have he (z) : max (w z - k) 0 = if k < w z then w z - k else 0 := by split <;> grind
  unfold excess
  simp_rw [he]
  rw [← sum_filter,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm k]
  rfl

theorem Profile.attains (h : Profile d s r w) {k : ℚ} (hk : 0 ≤ k) :
    loss d s k (high r k) = excess w k := by
  apply le_antisymm (h.upper _ _)
  rw [loss,h.tail,excess_tail]
  gcongr
  exact h.restrict k

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
