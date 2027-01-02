import Mettapedia.Combinatorics.WitnessRigidity.BooleanSliceSupports

/-!
# Circuit transfer from sparse Boolean tests to the minimum accepted layer
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
open Finset MvPolynomial
open scoped Classical

variable {V : Type*} {R : Type*} [CommRing R]

noncomputable section

variable {S T U : Set (MvPolynomial V R)} {f g : MvPolynomial V R} {n m k : ℕ}

variable [DecidableEq V] {t u : Finset V}

open SignedMarginal

variable [Fintype V] {F : Visible V}

variable {w : Finset V → R}

def slice (k : ℕ) (g : Finset V → R) : MvPolynomial V R :=
  ∑ s ∈ univ with k = s.card, C (g s) * ∏ i ∈ s, X i

theorem layer_eq (hw : Balanced F w) (hf : Lower F) (h : Covers F k f) :
    homogeneousComponent k (layer w f) = slice k (aggregate f) := by
  rw [layer_slice hw hf h,← sum_fiberwise f.support (fun d => d.support),slice,sum_filter]
  apply sum_congr rfl
  intro s _
  have he (d : V →₀ ℕ) (hd : d ∈ f.support.filter (fun d => d.support = s)) :
      homogeneousComponent k (term univ d (f.coeff d)) =
        if k = s.card then C (f.coeff d) * ∏ i ∈ s, X i else 0 := by
    rw [part_term _ _ _ (subset_univ _),(mem_filter.mp hd).2]
  rw [sum_congr rfl he]
  by_cases hs : k = s.card
  · simp only [hs,ite_true,aggregate,map_sum,sum_mul]
  simp only [hs,ite_false,sum_const_zero]

theorem minimum_eq (hw : Balanced F w) (hf : Lower F) (h : Covers F k f)
    (hz : ∀ s : Finset V, s.card < k → eval (point R s) f = 0) :
    homogeneousComponent k (layer w f) = slice k (fun s => eval (point R s) f) := by
  rw [layer_eq hw hf h]
  apply sum_congr rfl
  intro t ht
  have he := (mem_filter.mp ht).2
  rw [threshold f t (fun s hs => hz _ (by have := card_lt_card hs; omega))]

def price (F : Visible V) (k n : ℕ) := (bill F * (n+9) + 1) * fee k

theorem Cost.weighted (hc : Cost f n) (hw : Balanced F w) (hf : Lower F) (h : Covers F k f)
    (hz : ∀ s : Finset V, s.card < k → eval (point R s) f = 0) :
    Cost (slice k (fun s => eval (point R s) f)) ((work w * (n+9) + 1) * fee k) := by
  rw [← minimum_eq hw hf h hz]
  exact (hc.layer w).extract k

theorem work_beta (R : Type*) [CommRing R] (F : Visible V) : work (beta R F) ≤ bill F := by
  unfold bill work
  apply sum_le_sum_of_subset
  intro t ht
  exact mem_filter.mpr ⟨mem_univ _,fun he => (mem_filter.mp ht).2 (by simp [beta,he])⟩

theorem Cost.minimum (hc : Cost f n) (hf : Lower F) (h : Covers F k f)
    (hz : ∀ s : Finset V, s.card < k → eval (point R s) f = 0) :
    Cost (slice k (fun s => eval (point R s) f)) (price F k n) := by
  exact Make.more (hc.weighted (beta_balanced R F) hf h hz)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ (work_beta R F)) _))

/-- Only Boolean agreement through cardinality k is required. -/
theorem transfer (hc : Cost f n) (hf : Lower F) (h : Covers F k f)
    {g : Finset V → R} (ha : ∀ s : Finset V, s.card ≤ k → eval (point R s) f = g s)
    (hz : ∀ s : Finset V, s.card < k → g s = 0) :
    Cost (slice k g) (price F k n) := by
  have he : slice k g = slice k (fun s => eval (point R s) f) := by
    apply sum_congr rfl
    intro s hs
    rw [← ha s (mem_filter.mp hs).2.ge]
  rw [he]
  exact hc.minimum hf h (fun s hs => (ha s hs.le).trans (hz s hs))

end

end Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
