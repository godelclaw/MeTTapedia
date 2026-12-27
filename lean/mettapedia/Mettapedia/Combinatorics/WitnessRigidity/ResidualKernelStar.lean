import Mettapedia.Combinatorics.WitnessRigidity.SubsetTestExponential

/-!
# A kernel vector from a single repeated coefficient row
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ResidualKernel
open Matrix Finset EdgeRank SubsetTest Equiv
open scoped Classical

variable {K V D R : Type*} [Field K] [Fintype V] [DecidableEq V] [Fintype D]
  [DecidableEq D] [CommRing R] {p t d : ℕ}

def lift (b : V → R) (U : Finset V) (J : Slice V t) :=
  if U ⊆ J.val then ∏ x ∈ J.val \ U, b x else 0

def link (b : V → R) (L : Finset V) (J : Slice V t) :=
  if J.val ⊆ L then ∑ x ∈ L \ J.val, b x else 0

omit [Fintype V] in
theorem unique (L : Finset V) (h : L.card = t+1) (J : Slice V t) (sub : J.val ⊆ L) :
    ∃ x ∈ L, L \ J.val = {x} ∧ L.erase x = J.val := by
  obtain ⟨x,hx,he⟩ := exists_eq_insert_iff.mpr ⟨sub,by rw [J.property,h]⟩
  subst L
  simp [hx]

theorem star (b : V → R) (L U : Finset V) (h : L.card = t+1) (hu : U ⊆ L) :
    (∑ J : Slice V t, link b L J * lift b U J) =
      ((L \ U).card : R) * ∏ x ∈ L \ U, b x := by
  let ok (J : Slice V t) := J.val ⊆ L ∧ U ⊆ J.val
  have drop : (∑ J : Slice V t, link b L J * lift b U J) =
      ∑ J : Slice V t with ok J, link b L J * lift b U J := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro J _ no
    by_cases hj : J.val ⊆ L
    · have bad : ¬ U ⊆ J.val := fun z => no (mem_filter.mpr ⟨mem_univ _,hj,z⟩)
      simp [lift,bad]
    simp [link,hj]
  have rep : ((L \ U).card : R) * (∏ x ∈ L \ U, b x) =
      ∑ _x ∈ L \ U, ∏ x ∈ L \ U, b x := by rw [sum_const,nsmul_eq_mul]
  rw [drop,rep,eq_comm]
  let eraseOne (x : V) (hx : x ∈ L \ U) : Slice V t :=
    ⟨L.erase x,by rw [card_erase_of_mem (mem_sdiff.mp hx).1,h,Nat.add_sub_cancel]⟩
  refine sum_bij eraseOne ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,erase_subset _ _,subset_erase.mpr ⟨hu,(mem_sdiff.mp hx).2⟩⟩
  · intro x hx y hy eq
    by_contra ne
    have e : L.erase x = L.erase y := congrArg Subtype.val eq
    exact notMem_erase x L (e.symm ▸ (mem_erase.mpr ⟨ne,(mem_sdiff.mp hx).1⟩))
  · intro J hJ
    obtain ⟨_,sub,inc⟩ := mem_filter.mp hJ
    obtain ⟨x,hx,_,e⟩ := unique L h J sub
    have no : x ∉ U := fun z => notMem_erase _ _ (e.symm ▸ inc z)
    exact ⟨x,mem_sdiff.mpr ⟨hx,no⟩,Subtype.ext e⟩
  intro x hx
  obtain ⟨a,c⟩ := mem_sdiff.mp hx
  have eq : L \ L.erase x = {x} := by
    ext y
    by_cases e : y = x <;> simp [e,a]
  have sub : U ⊆ L.erase x := subset_erase.mpr ⟨hu,c⟩
  simp only [eraseOne,link,lift,erase_subset,sub,↓reduceIte,eq,sum_singleton,erase_sdiff_comm]
  rw [mul_comm,prod_erase_mul _ _ hx]

theorem annihilates (b : V → R) (L U : Finset V) (h : L.card = t+1)
    (hu : U.card + p = t+1) (zero : (p : R) = 0) :
    (∑ J : Slice V t, link b L J * lift b U J) = 0 := by
  by_cases inc : U ⊆ L
  · rw [star b L U h inc,card_sdiff_of_subset inc,h,← hu,Nat.add_sub_cancel_left,zero,zero_mul]
  refine sum_eq_zero fun J _ => ?_
  by_cases hj : J.val ⊆ L
  · have no : ¬ U ⊆ J.val := fun z => inc (z.trans hj)
    simp [lift,no]
  simp [link,hj]

end Mettapedia.Combinatorics.WitnessRigidity.ResidualKernel
