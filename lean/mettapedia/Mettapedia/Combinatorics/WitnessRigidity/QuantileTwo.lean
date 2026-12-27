import Mettapedia.Combinatorics.WitnessRigidity.QuantileGluing
import Mathlib.Algebra.Order.Group.Int

/-!
# Two samples characterize universal ordered realization
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Quantile
open Finset LatticePacking
open scoped Classical

variable {I Ω B M : Type*} {A : I → Type*}
variable [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]

noncomputable section

def pair (x y : ∀ i, A i) (i : I) (a : A i) : ℤ :=
  (if x i = a then 1 else 0) + (if y i = a then 1 else 0)

def sample (x y : B) (r : Bool) := if r then x else y

theorem pair_realizes (x y : ∀ i, A i) :
    Realizes univ (fun _ : Bool => (1 : ℤ)) (sample x y) (pair x y) 2 := by
  constructor
  · simp
  · rw [Fintype.sum_bool]; decide
  · intro i a
    rw [mass,sum_filter,Fintype.sum_bool]
    rfl

theorem pair_rows [∀ i, Fintype (A i)] (x y : ∀ i, A i) : Rows (pair x y) 2 := by
  refine ⟨?_,?_⟩
  · intro i a
    unfold pair
    split <;> split <;> decide
  · intro i
    simp_rw [← (pair_realizes x y).marg]
    rw [sum_mass,(pair_realizes x y).total]

variable [∀ i, LinearOrder (A i)]

theorem pair_sort (x y : ∀ i, A i) : pair (x ⊓ y) (x ⊔ y) = pair x y := by
  funext i a
  unfold pair
  rw [Pi.inf_apply,Pi.sup_apply]
  rcases le_total (x i) (y i) with h|h
  · rw [inf_eq_left.mpr h,sup_eq_right.mpr h]
  · rw [inf_eq_right.mpr h,sup_eq_left.mpr h,add_comm]

theorem pair_sorted {x y : ∀ i, A i} (h : x ≤ y) :
    ∃ t w, Sorted t w (pair x y) 2 ∧ x ∈ t ∧ y ∈ t := by
  let f := sample x y
  let v : Bool → ℤ := fun _ => 1
  let s := univ.image f
  have he (a) : a ∈ s ↔ a = x ∨ a = y := by
    simp only [s,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨_|_,rfl⟩
      · exact .inr rfl
      · exact .inl rfl
    · rintro (rfl|rfl)
      · exact ⟨true,rfl⟩
      · exact ⟨false,rfl⟩
  refine ⟨s,mass univ v f,⟨(pair_realizes x y).push,?_,?_⟩,
    (he x).mpr (.inl rfl),(he y).mpr (.inr rfl)⟩
  · intro z hz
    obtain ⟨b,hb,hf⟩ := mem_image.mp hz
    exact lt_of_lt_of_le (show 0 < v b by exact Int.zero_lt_one)
      (single_le_sum (f := v) (fun _ _ => Int.zero_lt_one.le)
        (mem_filter.mpr ⟨hb,hf⟩))
  · intro a ha b hb
    rcases (he a).mp ha with rfl|rfl <;> rcases (he b).mp hb with rfl|rfl <;>
      first | exact .inl le_rfl | exact .inl h | exact .inr h

variable [∀ i, Fintype (A i)]

theorem Sorted.same_support {t t' : Finset (∀ i, A i)} {w w' : (∀ i, A i) → M}
    {μ : ∀ i, A i → M} {m : M} (h : Sorted t w μ m) (h' : Sorted t' w' μ m) : t = t' := by
  ext x
  have he := congrFun (h.unique h') x
  unfold atom at he
  constructor
  · intro hx
    by_contra hn
    rw [ite_eq_left hx,ite_eq_right hn] at he
    exact (h.pos x hx).ne' he
  · intro hx
    by_contra hn
    rw [ite_eq_right hn,ite_eq_left hx] at he
    exact (h'.pos x hx).ne he

/-- Two units of integral mass already test the universal property. -/
theorem stable_iff_two [Fintype I] (R : (∀ i, A i) → Prop) :
    Stable R ↔ ∀ μ : (∀ i, A i → ℤ), Rows μ 2 → Admits R μ 2 →
      ∃ t w, Sorted t w μ 2 ∧ ∀ z ∈ t, R z := by
  constructor
  · intro h μ hμ ha
    obtain ⟨t,w,hs⟩ := exists_sorted hμ (by decide)
    exact ⟨t,w,hs,fun z hz => hs.local_law id h ha hz⟩
  intro h
  have both (x) (hx : R x) (y) (hy : R y) : R (x ⊓ y) ∧ R (x ⊔ y) := by
    have ha := (pair_realizes x y).admits (R := R)
      (fun z _ => by cases z; exact hy; exact hx)
    obtain ⟨t,w,hs,hr⟩ := h _ (pair_rows x y) ha
    obtain ⟨r,q,hq,hl,hu⟩ := pair_sorted (show x ⊓ y ≤ x ⊔ y from inf_le_left.trans le_sup_left)
    rw [pair_sort] at hq
    rw [← hq.same_support hs] at hr
    exact ⟨hr _ hl,hr _ hu⟩
  exact ⟨fun x hx y hy => (both x hx y hy).1,fun x hx y hy => (both x hx y hy).2⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Quantile
