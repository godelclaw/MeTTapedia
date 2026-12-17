import Mettapedia.Combinatorics.WitnessRigidity.SyndromeLiteral

/-!
# Branches indexed by fixed bits and a syndrome

All attainable keys give whole additive fibres. The same choice of
free positions suffices to make the physical bits pins or signed copies
on every branch.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Syndrome

open Module

variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module F V]
  {c : ι → V} {d : ι → F} {Y T U A B S x y : Finset ι} {i j : ι}
variable {M : Finset (Finset ι)} {b : F}
variable [DecidableEq V] {k : Finset ι × V}

def key (c : ι → V) (S T z : Finset ι) := (z ∩ (S \ T),total c (z ∩ T))

def branch (M : Finset (Finset ι)) (c : ι → V) (S T : Finset ι) (k : Finset ι × V) :=
  M.filter fun z => key c S T z = k

structure Reduced (M : Finset (Finset ι)) (S T : Finset ι) (c : ι → V) : Prop where
  free : T ⊆ S
  exact : ∀ k ∈ M.image (key c S T), projection (branch M c S T k) T = fibre T c k.2
  copies : ∀ k, CopyBasis (branch M c S T k) T

omit [Module F V] in
theorem mem_branch : x ∈ branch M c S T k ↔
    x ∈ M ∧ x ∩ (S \ T) = k.1 ∧ total c (x ∩ T) = k.2 := by
  simp [branch,key,Prod.ext_iff]

omit [Module F V] [DecidableEq V] in
theorem decompose (s : T ⊆ S) {G : Type*} [AddCommMonoid G] (d : ι → G) (z : Finset ι) :
    total d (z ∩ S) = total d (z ∩ (S \ T)) + total d (z ∩ T) := by
  rw [← total_union d ((sdiff_disjoint.mono_left inter_subset_right).mono_right
    inter_subset_right),split z s]

omit [Module F V] in
theorem Saturated.exact (h : Saturated M S T c) (s : T ⊆ S)
    (hk : k ∈ M.image (key c S T)) :
    projection (branch M c S T k) T = fibre T c k.2 := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
  let a := z ∩ (S \ T)
  ext w
  rw [projection,mem_image,fibre,mem_filter,mem_powerset]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨inter_subset_right,(mem_branch.mp hx).2.2⟩
  rintro ⟨hw,e⟩
  obtain ⟨le,k₁,k₂,d⟩ := merge s hw (show a ⊆ S \ T from inter_subset_right)
  have he : z ∩ S ∩ (S \ T) = (a ∪ w) ∩ (S \ T) := by
    rw [k₁,inter_assoc,inter_eq_right.mpr sdiff_subset]
  have v : total c (z ∩ S) = total c (a ∪ w) := by
    rw [decompose s,total_union c d]
    exact congrArg (total c a + ·) e.symm
  obtain ⟨u,hu,eq⟩ := mem_image.mp
    (h _ (mem_image_of_mem (fun z => z ∩ S) hz) _ le he v)
  change u ∩ S = _ at eq
  have t : u ∩ T = w := by rw [← k₂,← eq,inter_assoc,inter_eq_right.mpr s]
  refine ⟨u,mem_branch.mpr ⟨hu,?_,?_⟩,t⟩
  · change _ = a
    rw [← k₁,← eq,inter_assoc,inter_eq_right.mpr sdiff_subset]
  rw [t]
  exact e

/-- Once a set Y of freely extendible coordinates is known, at most
the dimension of the syndrome space is spent on further controls. -/
theorem Saturated.reduce [Module.Finite F V] (h : Saturated M S Y c)
    (s : Y ⊆ S) (full : Full M Y) (out : Outputs M S) :
    ∃ T ⊆ Y, Y.card ≤ T.card + finrank F V ∧ Reduced M S T c := by
  obtain ⟨T,sub,sz,direction⟩ := controls c Y
  have t := sub.trans s
  refine ⟨T,sub,sz,t,fun _ e => (h.sub sub).exact t e,?_⟩
  intro k i
  obtain ⟨a,d,r⟩ := out i
  have unary := direction d (h.thin s full r)
  apply unary.wired (b := a + total d k.1) k.2
  · intro z hz
    obtain ⟨m,e,_⟩ := mem_branch.mp hz
    rw [r z m,decompose t,e,add_assoc]
  exact fun z hz => (mem_branch.mp hz).2.2

omit [Module F V] in
theorem key_count [Fintype V] (c : ι → V) (M : Finset (Finset ι)) (S T : Finset ι) :
    (M.image (key c S T)).card ≤ 2^(S \ T).card * Fintype.card V := by
  have le : M.image (key c S T) ⊆ (S \ T).powerset ×ˢ (univ : Finset V) := by
    intro k hk
    obtain ⟨z,_,rfl⟩ := mem_image.mp hk
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_univ _⟩
  simpa only [card_product,card_powerset,card_univ] using card_le_card le

omit [Module F V] in
theorem Reduced.weighted {R : Type*} [CommSemiring R] [Fintype ι]
    (h : Reduced M S T c) :
    ∃ C : Finset ι × V → ι → Output ι, (∀ k, Uses (C k) T) ∧
      ∀ w : ι → F → R, partition M w = ∑ k ∈ M.image (key c S T),
        Output.offset (C k) w 0 *
          (enumerator T c (Output.inputs (C k) w)).coeff k.2 := by
  choose C uses sums using fun k => (h.copies k).partition_eq (R := R)
  refine ⟨C,uses,?_⟩
  intro w
  have rows : partition M w =
      ∑ k ∈ M.image (key c S T), partition (branch M c S T k) w :=
    (sum_fiberwise_of_maps_to (fun z hz => mem_image_of_mem (key c S T) hz) (mass w)).symm
  rw [rows]
  apply sum_congr rfl
  intro k hk
  rw [sums k w,h.exact k hk,enumerator_coeff,fibre]

end Syndrome

end Mettapedia.Combinatorics.WitnessRigidity
