import Mettapedia.Combinatorics.WitnessRigidity.SortedPriceModular
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int

/-!
# The price change is a nonnegative combination of elementary exchanges

The exchange lists depend on the target chain and the legal relation.
They do not depend on the price or on the initial law.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SortedPrice
open Finset Quantile
open scoped Classical

variable {I K : Type*} {A : I → Type*} [∀ i, LinearOrder (A i)]
variable {R : (∀ i, A i) → Prop}

noncomputable section

variable {Ω Γ : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
variable {s : Finset Ω} {t : Finset Γ} {w : Ω → K} {q : Γ → K}
variable {f : Ω → ∀ i, A i} {g : Γ → ∀ i, A i}
variable {μ : ∀ i, A i → K} {m : K} {p : (∀ i, A i) → K}

/-- The weighted sum works equally for probability laws and counts. -/
def price (s : Finset Ω) (w : Ω → K) (f : Ω → ∀ i, A i) (p : (∀ i, A i) → K) :=
  ∑ z ∈ s, w z * p (f z)

omit [∀ i, LinearOrder (A i)] [IsStrictOrderedRing K] in
theorem unary_row (h : Realizes s w f μ m) (i : I) [Fintype (A i)] (u : A i → K) :
    ∑ z ∈ s, w z * u (f z i) = ∑ a, μ i a * u a := by
  rw [← sum_fiberwise s (fun z => f z i) (fun z => w z * u (f z i))]
  apply sum_congr rfl
  intro a _
  rw [← h.marg,mass,sum_mul]
  apply sum_congr rfl
  intro z hz
  rw [(mem_filter.mp hz).2]

variable [Fintype I] [∀ i, Fintype (A i)]

omit [∀ i, LinearOrder (A i)] [IsStrictOrderedRing K] in
theorem price_table (h : Realizes s w f μ m) (hr : ∀ z ∈ s, R (f z))
    {c : K} {u : ∀ i, A i → K} (hp : ∀ x, R x → p x = c + ∑ i, u i (x i)) :
    price s w f p = m*c + ∑ i, ∑ a, μ i a * u i a := by
  calc
    _ = ∑ z ∈ s, w z * (c + ∑ i, u i (f z i)) :=
      sum_congr rfl fun z hz => by rw [hp _ (hr z hz)]
    _ = _ := by
      simp only [mul_add,mul_sum,sum_add_distrib,← sum_mul,h.total]
      rw [sum_comm]
      exact congrArg (m*c + ·) (sum_congr rfl fun i _ => unary_row h i (u i))

omit [∀ i, LinearOrder (A i)] [IsStrictOrderedRing K] in
theorem Unary.equal_price (hp : Unary R p) (h : Realizes s w f μ m)
    (h' : Realizes t q g μ m) (hs : ∀ z ∈ s, R (f z)) (ht : ∀ z ∈ t, R (g z)) :
    price s w f p = price t q g p := by
  obtain ⟨_,_,he⟩ := hp
  exact (price_table h hs he).trans (price_table h' ht he).symm

omit [IsStrictOrderedRing K] in
theorem difference (hr : Stable R) (h : Realizes s w f μ m)
    (h' : Realizes t q g μ m) (hs : ∀ z ∈ s, R (f z)) (ht : ∀ z ∈ t, R (g z))
    (chain : ∀ x ∈ t, ∀ y ∈ t, g x ≤ g y ∨ g y ≤ g x) :
    ∃ L : (∀ i, A i) → List ((∀ i, A i) × (∀ i, A i)),
      (∀ z, R z → Legal R (L z)) ∧ (∀ z ∈ t, L (g z) = []) ∧
      ∀ p : (∀ i, A i) → K, price s w f p - price t q g p =
        ∑ z ∈ s, w z * total p (L (f z)) := by
  have tr : Trace R (t.image g) := by
    constructor
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact ht x hx
    · intro a ha b hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      exact chain x hx y hy
  obtain ⟨L,hl,el,hL⟩ := tr.certificate hr K
  have eg : ∀ z ∈ t, L (g z) = [] := fun z hz => el _ (mem_image_of_mem g hz)
  refine ⟨L,hl,eg,fun p => ?_⟩
  have he := (hL p).equal_price h h' hs ht
  have er : price t q g (fun z => p z - total p (L z)) = price t q g p :=
    sum_congr rfl fun z hz => by simp [eg z hz,total]
  rw [er] at he
  simp only [price,mul_sub,sum_sub_distrib] at he
  unfold price
  rw [← he,sub_sub_cancel]

theorem submodular_price (hr : Stable R) (hp : SubmodularOn R p)
    (h : Realizes s w f μ m) (h' : Realizes t q g μ m)
    (hs : ∀ z ∈ s, R (f z)) (ht : ∀ z ∈ t, R (g z))
    (chain : ∀ x ∈ t, ∀ y ∈ t, g x ≤ g y ∨ g y ≤ g x) :
    price t q g p ≤ price s w f p := by
  obtain ⟨_,hl,_,he⟩ := difference hr h h' hs ht chain
  rw [← sub_nonneg,he]
  exact sum_nonneg fun z hz => mul_nonneg (h.nn z hz) (total_nonneg hp (hl _ (hs z hz)))

end

end Mettapedia.Combinatorics.WitnessRigidity.SortedPrice
