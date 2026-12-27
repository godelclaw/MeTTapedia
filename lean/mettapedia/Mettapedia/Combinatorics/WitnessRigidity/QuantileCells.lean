import Mettapedia.Combinatorics.WitnessRigidity.QuantileModel

/-!
# Packing assignments against the marginal capacities
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Quantile
open Finset LatticePacking
open scoped Classical

variable {I Ω B M : Type*} {A : I → Type*}
variable [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]

noncomputable section

def cells [Fintype I] (x : ∀ i, A i) : Finset (Sigma A) :=
  univ.image fun i => ⟨i, x i⟩

theorem mem_cells [Fintype I] (x : ∀ i, A i) (i : I) (a : A i) :
    (⟨i,a⟩ : Sigma A) ∈ cells x ↔ x i = a := by
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := mem_image.mp h
    obtain ⟨rfl,hx⟩ := Sigma.mk.inj hj
    exact eq_of_heq hx
  · rintro rfl
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem split_use {V : Type*} {r p q : Finset V}
    (h : ∀ v ∈ r, v ∈ p ∨ v ∈ q) : r ⊆ p ∪ q :=
  fun _ hv => mem_union.mpr (h _ hv)

theorem compatible [Fintype I] [∀ i, LinearOrder (A i)] :
    Compatible (cells (A := A)) := by
  constructor
  · intro x y
    apply split_use
    intro v hv
    rcases v with ⟨i,a⟩
    rw [mem_cells,Pi.inf_apply] at hv
    rw [mem_cells,mem_cells]
    rcases le_total (x i) (y i) with h|h
    · exact .inl ((inf_eq_left.mpr h).symm.trans hv)
    · exact .inr ((inf_eq_right.mpr h).symm.trans hv)
  · intro x y
    apply split_use
    intro v hv
    rcases v with ⟨i,a⟩
    rw [mem_cells,Pi.sup_apply] at hv
    rw [mem_cells,mem_cells]
    rcases le_total (x i) (y i) with h|h
    · exact .inr ((sup_eq_right.mpr h).symm.trans hv)
    · exact .inl ((sup_eq_left.mpr h).symm.trans hv)
  · intro x y z xy yz v hx hz
    rcases v with ⟨i,a⟩
    rw [mem_cells] at hx hz ⊢
    exact le_antisymm ((yz i).trans_eq hz) (hx.symm.trans_le (xy i))

def quota (μ : ∀ i, A i → M) (v : Sigma A) := μ v.1 v.2

omit [IsOrderedAddMonoid M] [LinearOrder M] in
theorem usage_eq [Fintype I] (t : Finset (∀ i, A i)) (w : (∀ i, A i) → M)
    (i : I) (a : A i) :
    usage cells w t ⟨i,a⟩ = mass t w (fun z => z i) a := by
  unfold usage mass
  congr 1
  ext
  simp only [mem_filter,mem_cells]

variable [Fintype I] [∀ i, Fintype (A i)]
variable {μ : ∀ i, A i → M} {m : M}
variable {s t : Finset (∀ i, A i)} {w : (∀ i, A i) → M}

/-- A cover of the full product contains a complete row. -/
theorem whole_row {c : Finset (Sigma A)} (hc : Hits univ cells c) :
    ∃ i, ∀ a : A i, (⟨i,a⟩ : Sigma A) ∈ c := by
  by_contra h
  have hh : ∀ i, ∃ a : A i, (⟨i,a⟩ : Sigma A) ∉ c := by
    intro i
    exact not_forall.mp (fun hi => h ⟨i,hi⟩)
  choose x hx using hh
  obtain ⟨⟨i,a⟩,hv,hi⟩ := hc x (mem_univ _)
  rw [mem_cells] at hi
  exact hx i (hi.symm ▸ hv)

theorem cover_bound (hμ : Rows μ m) {c : Finset (Sigma A)} (hc : Hits univ cells c) :
    m ≤ ∑ v ∈ c, quota μ v := by
  obtain ⟨i,hi⟩ := whole_row hc
  let g : A i → Sigma A := Sigma.mk i
  have sub : univ.image g ⊆ c := by
    intro v hv
    obtain ⟨a,_,rfl⟩ := mem_image.mp hv
    exact hi a
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (f := quota μ) fun v _ _ => hμ.nn v.1 v.2)
  rw [sum_image (by
    intro a _ b _ he
    exact eq_of_heq (Sigma.mk.inj he).2)]
  exact (hμ.total i).symm.le

theorem tight_rows [Nonempty I] (hμ : Rows μ m) (hp : Packing s cells (quota μ) t w)
    (hle : m ≤ ∑ z ∈ t, w z) : Realizes t w id μ m := by
  have h : ∀ i a, mass t w (fun z => z i) a ≤ μ i a := by
    intro i a
    rw [← usage_eq]
    exact hp.fits ⟨i,a⟩
  have he (i : I) : ∑ a, mass t w (fun z => z i) a = ∑ a, μ i a := by
    refine le_antisymm (sum_le_sum fun a _ => h i a) ?_
    rw [sum_mass,hμ.total]
    exact hle
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨hp.nn,by simpa only [sum_mass,hμ.total] using he i,?_⟩
  let cancel : IsOrderedCancelAddMonoid M :=
    { le_of_add_le_add_left := fun _ _ _ => le_of_add_le_add_left }
  exact fun j a => (sum_eq_sum_iff_of_le (fun b _ => h j b)).mp (he j) a (mem_univ _)

end

end Mettapedia.Combinatorics.WitnessRigidity.Quantile
