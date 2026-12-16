import Mettapedia.Combinatorics.WitnessRigidity.Projective

/-!
# Systematic binary affine codes attain minimum support

A list of affine output bits includes the message in designated
positions. In characteristic two its exact model indicator has degree
equal to the redundancy. The message positions give a pivot with
unit mass, so this statement supplies the pivot as well.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {I J K : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Field K] [DecidableEq K] {p : Finset I → Finset J} {e : I → J} {d : ℕ}

structure Systematic (K : Type*) [Field K] (e : I → J)
    (p : Finset I → Finset J) : Prop where
  reads : AffineBits K p
  direct : ∀ i x, e i ∈ p x ↔ i ∈ x

def codewords (p : Finset I → Finset J) : Finset (Finset J) := univ.image p

def truth (K : Type*) [Field K] (A : Finset (Finset J)) (x : Finset J) : K :=
  if x ∈ A then 1 else 0

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq K] in
theorem Systematic.injective (h : Systematic K e p) : Function.Injective p := by
  intro x y he
  ext i
  rw [← h.direct i,← h.direct i,he]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq K] in
theorem Systematic.position (h : Systematic K e p) : Function.Injective e := by
  intro i j he
  have hh : e j ∈ p {i} := he ▸ (h.direct i {i}).mpr (mem_singleton_self _)
  exact (mem_singleton.mp ((h.direct j _).mp hh)).symm

omit [Fintype J] [DecidableEq I] [DecidableEq K] in
theorem Systematic.card (h : Systematic K e p) :
    (codewords p).card = 2^Fintype.card I := by
  rw [codewords,card_image_of_injective _ h.injective,card_univ,Fintype.card_finset]

omit [DecidableEq I] [DecidableEq K] in
theorem Systematic.leading (h : Systematic K e p) :
    face (truth K (codewords p)) (univ.image e) ∅ = 1 := by
  classical
  have e₀ (x) : p x ∩ univ.image e = ∅ ↔ x = ∅ := by
    rw [← disjoint_iff_inter_eq_empty,disjoint_left]
    constructor
    · intro hd
      exact eq_empty_of_forall_notMem fun i hi =>
        hd ((h.direct i _).mpr hi) (mem_image_of_mem e (mem_univ i))
    · rintro rfl j hj he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact notMem_empty _ ((h.direct i ∅).mp hj)
  have he : cell (truth K (codewords p)) (univ.image e) ∅ = {p ∅} := by
    ext x
    rw [mem_cell,mem_singleton]
    simp only [truth,ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not,codewords,
      mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨⟨z,rfl⟩,hz⟩
      rw [(e₀ z).mp hz]
    · rintro rfl
      exact ⟨⟨∅,rfl⟩,(e₀ _).mpr rfl⟩
  rw [face_eq_sum,he,sum_singleton,truth,codewords,ite_eq_left (mem_image_of_mem p (mem_univ ∅))]

omit [DecidableEq K] in
theorem Systematic.order (h : Systematic K e p) (ht : (2:K) = 0) :
    Vanishes (truth K (codewords p)) (Fintype.card I) := by
  have hn : (-1:K) = 1 := by linear_combination -ht
  let g (x : Finset I) := (-1:K)^x.card
  have hi : Set.InjOn p {z | g z ≠ 0} := h.injective.injOn
  have he : transfer p g = truth K (codewords p) := by
    funext y
    by_cases hy : y ∈ codewords p
    · rw [truth,ite_eq_left hy]
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      rw [transfer_hit hi (show g x ≠ 0 by simp [g])]
      simp [g,hn]
    · rw [truth,ite_eq_right hy]
      exact transfer_zero fun z _ e => hy (mem_image.mpr ⟨z,mem_univ _,e⟩)
  rw [← he]
  exact (parity_order K I).transfer h.reads

omit [DecidableEq K] in
theorem Systematic.pivot (h : Systematic K e p) (ht : (2:K) = 0) :
    Pivot (twist (truth K (codewords p))) (univ.image e) := by
  have hn : (-1:K) = 1 := by linear_combination -ht
  have eq : twist (truth K (codewords p)) = truth K (codewords p) := by
    funext x; simp [twist,hn]
  rw [eq]
  refine ⟨?_,by rw [h.leading]; exact one_ne_zero⟩
  rw [card_image_of_injective _ h.position,card_univ]
  exact h.order ht

omit [DecidableEq K] in
theorem Systematic.degree_iff (h : Systematic K e p) (ht : (2:K) = 0) :
    DegreeLE (truth K (codewords p)) d ↔ Fintype.card J ≤ d + Fintype.card I := by
  have a := h.pivot ht
  have hs : (univ.image e).card = Fintype.card I := by
    rw [card_image_of_injective _ h.position,card_univ]
  rw [WitnessRigidity.degree_iff]
  exact ⟨fun h => by have := a.le h; omega,fun he => a.lower.mono (by omega)⟩

omit [DecidableEq I] in
theorem Systematic.weight (h : Systematic K e p) :
    weight (truth K (codewords p)) = 2^Fintype.card I := by
  have he : hits (truth K (codewords p)) = codewords p := by ext; simp [mem_hits,truth]
  exact (congrArg Finset.card he).trans h.card

end Mettapedia.Combinatorics.WitnessRigidity
