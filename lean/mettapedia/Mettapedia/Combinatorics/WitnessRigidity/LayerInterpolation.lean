import Mettapedia.Combinatorics.WitnessRigidity.LayerShape

/-!
# Prescribing values on any collection of layers

The cube table represents precisely the multilinear degree filtration.
Values may be prescribed on an arbitrary union of layers, and may vary
between layers. No symmetry of the polynomial is assumed.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LayerClosure

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  {n d j q : ℕ} {E : Set ℕ} {f : Finset ι → K}

theorem representation (h : DegreeLE f d) :
    ∃ c, (boolean K ι 1).Bounded d c ∧ f = (boolean K ι 1).apply c := by
  let c (t : Finset ι) := (-1:K)^t.card * face (twist f) (univ \ t) ∅
  refine ⟨c,?_,?_⟩
  · intro t ht
    have le : t.card ≤ Fintype.card ι := card_le_univ t
    change d < 1 * t.card at ht
    have e := (degree_iff.mp h) (univ \ t)
      (by rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega)
    simp [c,e]
  funext x
  have b := projected_expansion (twist f) univ x
  simp only [projected,inter_univ,signed,face_univ,twist,← mul_assoc,← mul_pow,
    neg_mul_neg,one_mul,one_pow,powerset_univ] at b
  rw [b]
  exact sum_congr rfl fun t _ => mul_comm _ _

theorem bounded_degree {c : Finset ι → K} (h : (boolean K ι 1).Bounded d c) :
    DegreeLE ((boolean K ι 1).apply c) d := by
  apply Cost.degree
  apply Cost.sum (p := fun t x => monomial K t x * c t)
  intro t _
  by_cases ht : t.card ≤ d
  · exact ((monomial_cost K t).mul (Cost.constant _)).mono (by omega)
  have he := h t (by simpa [boolean] using not_le.mp ht)
  simpa [he] using (Cost.constant (ι := ι) (0:K)).mono (Nat.zero_le d)

theorem interpolate_iff (v : ℕ → K) :
    Interpolate (boolean K ι 1) d E v ↔
      ∃ g : Finset ι → K, DegreeLE g d ∧ ∀ x, x.card ∈ E → g x = v x.card := by
  simp only [Interpolate,show ∀ x, (boolean K ι 1).wt x = x.card from fun x => one_mul _]
  constructor
  · rintro ⟨c,hc,he⟩
    exact ⟨_,bounded_degree hc,he⟩
  rintro ⟨g,hg,he⟩
  obtain ⟨c,hc,rfl⟩ := representation hg
  exact ⟨_,hc,he⟩

def box (K : Type*) [Field K] (p n : ℕ) := (Grid.compress p 1 n).table K

theorem box_interpolate (p : ℕ) [Fact p.Prime] [CharP K p] (v : ℕ → K)
    (card : Fintype.card ι = n) :
    Interpolate (box K p n) d E v ↔
      ∃ g : Finset ι → K, DegreeLE g d ∧ ∀ x, x.card ∈ E → g x = v x.card := by
  have a := boolean_reindex K 1 (Fintype.equivFinOfCardEq card)
  have h := a.trans (Grid.compress_spec K p 1 n)
  exact h.symm.interpolate.trans (interpolate_iff v)

/-- Failure of membership in the degree-d closure at layer j. -/
def Separates (K ι : Type*) [Field K] [Fintype ι] [DecidableEq ι]
    (d : ℕ) (E : Set ℕ) (j : ℕ) : Prop :=
  ∃ g : Finset ι → K, DegreeLE g d ∧ (∀ x, x.card ∈ E → g x = 0) ∧
    ∃ x, x.card = j ∧ g x ≠ 0

def ConstantTest {X : Type*} [Fintype X] (A : Table K X) (d : ℕ) (E : Set ℕ) (j : ℕ) :=
  j ∉ E ∧ Interpolate A d (insert j E) (fun k => if k = j then 1 else 0)

theorem constant_test (p : ℕ) [Fact p.Prime] [CharP K p] (card : Fintype.card ι = n)
    (hj : j ≤ n) :
    ConstantTest (box K p n) d E j ↔
      ∃ g : Finset ι → K, DegreeLE g d ∧ (∀ x, x.card ∈ E → g x = 0) ∧
        ∀ x, x.card = j → g x = 1 := by
  rw [ConstantTest,box_interpolate p _ card]
  constructor
  · rintro ⟨ne,g,hg,he⟩
    refine ⟨g,hg,?_,?_⟩
    · intro x hx
      have nj : x.card ≠ j := by intro e; exact ne (e ▸ hx)
      simpa [nj] using he x (Set.mem_insert_of_mem _ hx)
    intro x hx
    simpa [hx] using he x (by rw [hx]; exact Set.mem_insert _ _)
  rintro ⟨g,hg,z,one⟩
  have ne : j ∉ E := by
    intro mem
    obtain ⟨x,_,hx⟩ := exists_subset_card_eq
      (show j ≤ (univ : Finset ι).card by rw [card_univ,card]; exact hj)
    exact zero_ne_one ((z x (hx.symm ▸ mem)).symm.trans (one x hx))
  refine ⟨ne,g,hg,?_⟩
  intro x hx
  split
  · rename_i e; exact one x e
  rename_i e
  exact z x ((Set.mem_insert_iff.mp hx).resolve_left e)

theorem constant_test_of_constant (p : ℕ) [Fact p.Prime] [CharP K p]
    (card : Fintype.card ι = n) (hf : DegreeLE f d) (z : ∀ x, x.card ∈ E → f x = 0)
    {x : Finset ι} (hx : x.card = j) (ne : f x ≠ 0)
    (same : ∀ y, y.card = j → f y = f x) :
    ConstantTest (box K p n) d E j := by
  have hj : j ≤ n := hx ▸ card ▸ card_le_univ x
  rw [constant_test p card hj]
  refine ⟨fun y => (f x)⁻¹ * f y,
    (((Cost.constant _).mul hf.cost).mono (by omega)).degree,?_,?_⟩
  · intro y hy
    simp [z y hy]
  intro y hy
  simp [same y hy,ne]

theorem ConstantTest.separates {p : ℕ} [Fact p.Prime] [CharP K p]
    (h : ConstantTest (box K p n) d E j) (card : Fintype.card ι = n) (hj : j ≤ n) :
    Separates K ι d E j := by
  obtain ⟨g,hg,z,one⟩ := (constant_test p card hj).mp h
  obtain ⟨x,_,hx⟩ := exists_subset_card_eq
    (show j ≤ (univ : Finset ι).card by rw [card_univ,card]; exact hj)
  exact ⟨g,hg,z,x,hx,by rw [one x hx]; exact one_ne_zero⟩

end LayerClosure

end Mettapedia.Combinatorics.WitnessRigidity
