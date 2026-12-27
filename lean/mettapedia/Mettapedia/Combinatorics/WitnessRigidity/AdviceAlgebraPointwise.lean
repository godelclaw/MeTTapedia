import Mettapedia.Combinatorics.WitnessRigidity.AdviceAlgebraFlat

/-!
# Pointwise multiplication realizes the full triangular capacity

Label each coordinate by a distinct unordered pair with repetitions.
Take the incidence function of each letter. A product at two different
letters singles out one coordinate. A square contains the diagonal
coordinate and all incident off-diagonal ones.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceAlgebra
open Finset Module Submodule PrefixRank CutGap ScalarAdvice PureAdvice
open scoped Classical

variable {K D I J U : Type*} [Field K] [CommRing D] [Algebra K D]
noncomputable section

def hit (K : Type*) [Field K] (e : J ↪ Sym2 I) (i : I) (j : J) : K :=
  if i ∈ e j then 1 else 0

def cell (K : Type*) [Field K] (e : J ↪ Sym2 I) (p : Sym2 I) (j : J) : K :=
  if e j = p then 1 else 0

def cover (K : Type*) [Field K] (e : J ↪ Sym2 I) : Submodule K (J → K) :=
  span K (Set.range fun t : I × I => hit K e t.1 * hit K e t.2)

theorem product (e : J ↪ Sym2 I) (i k : I) : hit K e i * hit K e k ∈ cover K e :=
  subset_span ⟨(i,k),rfl⟩

theorem off (e : J ↪ Sym2 I) {i k : I} (ne : i ≠ k) : cell K e s(i,k) ∈ cover K e := by
  have eq : hit K e i * hit K e k = cell K e s(i,k) := by
    funext j
    simp only [Pi.mul_apply,hit,cell,← Sym2.mem_and_mem_iff ne]
    split_ifs <;> simp_all
  rw [← eq]
  exact product _ _ _

variable [Fintype I]

theorem diagonal (e : J ↪ Sym2 I) (i : I) : cell K e s(i,i) ∈ cover K e := by
  let c (p : Sym2 I) := if i ∈ p then cell K e p else 0
  have all : ∑ p, c p = hit K e i * hit K e i := by
    funext j
    rw [Finset.sum_apply,sum_eq_single (e j)]
    · by_cases h : i ∈ e j <;> simp [h,c,cell,hit]
    · intro p _ ne
      by_cases h : i ∈ p <;> simp [h,c,cell,Ne.symm ne]
    · simp
  have rest : (∑ p ∈ univ.erase s(i,i), c p) ∈ cover K e := by
    apply Submodule.sum_mem
    intro p hp
    obtain ⟨ne,_⟩ := mem_erase.mp hp
    induction p using Sym2.inductionOn with
    | _ a b =>
      unfold c
      split
      · next h =>
        apply off
        rintro rfl
        simp [Sym2.mem_iff] at h
        exact ne (by rw [h])
      · exact zero_mem _
  rw [← add_sum_erase _ c (mem_univ s(i,i))] at all
  have eq := eq_sub_of_add_eq all
  rw [show c s(i,i) = cell K e s(i,i) by simp [c]] at eq
  rw [eq]
  exact sub_mem (product _ _ _) rest

theorem any_cell (e : J ↪ Sym2 I) (p : Sym2 I) : cell K e p ∈ cover K e := by
  induction p using Sym2.inductionOn with
  | _ i j =>
    by_cases h : i = j
    · subst j
      exact diagonal _ _
    · exact off _ h

theorem covers [Fintype J] (e : J ↪ Sym2 I) (f : J → K) : f ∈ cover K e := by
  have eq : f = ∑ j, f j • cell K e (e j) := by
    funext j
    simp [Finset.sum_apply,cell,e.injective.eq_iff,mul_ite]
  rw [eq]
  exact Submodule.sum_mem _ (fun j _ => (cover K e).smul_mem _ (any_cell _ _))

theorem all_coordinates [Fintype J] (e : J ↪ Sym2 I) (f : U → J → K) :
    Supplies K (fun i => mark K (hit K e i)) (output K ∘ f) := by
  let g := fun i => mark K (hit K e i)
  have gen (i : I) : g i ∈ Algebra.adjoin K (Set.range g) :=
    Algebra.subset_adjoin ⟨i,rfl⟩
  intro u
  apply output_span _ (covers e (f u))
  intro p
  rw [← marks]
  exact mul_mem (gen p.1) (gen p.2)

theorem exact_threshold [Fintype J] [Nonempty J] (K : Type*) [Field K] :
    (∃ g : I → base K (J → K), Supplies K g (output K ∘ (id : (J → K) → J → K))) ↔
      Fintype.card J ≤ (Fintype.card I + 1).choose 2 := by
  constructor
  · rintro ⟨g,h⟩
    have e : Set.range (id : (J → K) → J → K) = Set.univ := Set.range_id
    have b := PureAdvice.bound (f := (id : (J → K) → J → K)) h
    rw [e,span_univ,finrank_top,finrank_pi] at b
    exact b
  · intro le
    rw [← Sym2.card] at le
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
    exact ⟨_,all_coordinates e id⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceAlgebra
