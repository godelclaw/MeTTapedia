import Mettapedia.Combinatorics.WitnessRigidity.SortedPriceBudgets

/-!
# Two equally weighted atoms suffice to test universal price comparisons
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SortedPrice
open Finset Quantile
open scoped Classical

variable {I K : Type*} {A : I → Type*} [∀ i, LinearOrder (A i)]
variable {R : (∀ i, A i) → Prop}

noncomputable section

variable [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : (∀ i, A i) → K}

/-- Compare the cost of the sorted law with that of any legal matching law. -/
def Compares (R : (∀ i, A i) → Prop) (p : (∀ i, A i) → K) (cmp : K → K → Prop) :=
  ∀ (μ : ∀ i, A i → K) m s w t q, Realizes s w id μ m → Sorted t q μ m →
    (∀ z ∈ s, R z) → (∀ z ∈ t, R z) → cmp (price t q id p) (price s w id p)

def counts (K : Type*) [CommRing K] (x y : ∀ i, A i) (i : I) (a : A i) : K :=
  (if x i = a then 1 else 0) + (if y i = a then 1 else 0)

theorem two_samples (x y : ∀ i, A i) :
    Realizes univ (fun _ : Bool => (1 : K)) (sample x y) (counts K x y) (1+1) := by
  constructor
  · exact fun _ _ => zero_le_one
  · rw [Fintype.sum_bool]
  · intro i a
    rw [mass,sum_filter,Fintype.sum_bool]
    simp [sample,counts]

omit [∀ i, LinearOrder (A i)] [LinearOrder K] [IsStrictOrderedRing K] in
theorem two_price (x y : ∀ i, A i) (p : (∀ i, A i) → K) :
    price univ (fun _ : Bool => 1) (sample x y) p = p x + p y := by
  rw [price,Fintype.sum_bool,one_mul,one_mul]
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem counts_sort (x y : ∀ i, A i) :
    counts K (x ⊓ y) (x ⊔ y) = counts K x y := by
  funext i a
  unfold counts
  rw [Pi.inf_apply,Pi.sup_apply]
  rcases le_total (x i) (y i) with h|h
  · rw [inf_eq_left.mpr h,sup_eq_right.mpr h]
  · rw [inf_eq_right.mpr h,sup_eq_left.mpr h,add_comm]

theorem two_sorted {x y : ∀ i, A i} (h : x ≤ y) :
    Sorted (univ.image (sample x y)) (mass univ (fun _ : Bool => 1) (sample x y))
      (counts K x y) (1+1) := by
  refine ⟨(two_samples x y).push,?_,?_⟩
  · intro z hz
    obtain ⟨r,hr,hf⟩ := mem_image.mp hz
    exact lt_of_lt_of_le zero_lt_one
      (single_le_sum (f := fun _ => (1 : K)) (fun _ _ => zero_le_one)
        (mem_filter.mpr ⟨hr,hf⟩))
  · intro u hu v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    cases i <;> cases j <;> first | exact .inl le_rfl | exact .inl h | exact .inr h

omit [∀ i, LinearOrder (A i)] in
theorem two_legal {x y : ∀ i, A i} (hx : R x) (hy : R y) :
    ∀ z ∈ univ.image (sample x y), R z := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  cases i
  · exact hy
  · exact hx

theorem Compares.test {cmp : K → K → Prop} (h : Compares R p cmp) (hr : Stable R)
    {x y : ∀ i, A i} (hx : R x) (hy : R y) :
    cmp (p (x ⊓ y) + p (x ⊔ y)) (p x + p y) := by
  have hs := two_sorted (K := K) (show x ⊓ y ≤ x ⊔ y from inf_le_left.trans le_sup_left)
  rw [counts_sort] at hs
  have hh := h _ _ _ _ _ _ (two_samples x y).push hs (two_legal hx hy)
    (two_legal (hr.meet _ hx _ hy) (hr.join _ hx _ hy))
  rwa [push_price,push_price,two_price,two_price] at hh

variable [Fintype I] [∀ i, Fintype (A i)]

theorem never_increases (hr : Stable R) :
    Compares R p (· ≤ ·) ↔ SubmodularOn R p := by
  refine ⟨fun h _ hx _ hy => h.test hr hx hy,?_⟩
  intro hp _ _ _ _ _ _ h g hs ht
  exact submodular_price hr hp h g.toRealizes hs ht g.chain

theorem preserved (hr : Stable R) :
    Compares R p (· = ·) ↔ Unary R p := by
  refine ⟨fun h => (modular_iff_unary hr).mp (fun _ hx _ hy => h.test hr hx hy),?_⟩
  intro hp _ _ _ _ _ _ h g hs ht
  exact hp.equal_price g.toRealizes h ht hs

end

end Mettapedia.Combinatorics.WitnessRigidity.SortedPrice
