import Mettapedia.Combinatorics.WitnessRigidity.Endpoint
import Mettapedia.Combinatorics.WitnessRigidity.Boundary

/-!
# Sharpness against arbitrary affine parametrizations

The six points have thirty distinct nonzero ordered differences.
An affine image of three ternary coordinates can realize at most
twenty-seven differences in total, even if the parameters are allowed
all three field values and their admissible set is arbitrary.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {f g h : Finset ι → K} {Y y x z : Finset ι} {i j : ι}

variable {J : Type*} [Fintype J] {A : Finset (Finset ι)} {S : Finset ι}

def differences (K : Type*) [Field K] [DecidableEq K] (A : Finset (Finset ι)) :=
  (A ×ˢ A).image fun p i => bit K i p.1 - bit K i p.2

theorem difference_bound [DecidableEq J] [Fintype K]
    (c : ι → K) (b : ι → J → K)
    (cover : ∀ x ∈ A, ∃ z : J → K, ∀ i, bit K i x = c i + ∑ j, z j * b i j) :
    (differences K A).card ≤ (Fintype.card K) ^ (Fintype.card J) := by
  let L := fun (z : J → K) i => ∑ j, z j * b i j
  have sub : differences K A ⊆ univ.image L := by
    apply image_subset_iff.mpr
    rintro ⟨x,y⟩ h
    obtain ⟨u,hu⟩ := cover x (mem_product.mp h).1
    obtain ⟨v,hv⟩ := cover y (mem_product.mp h).2
    refine mem_image.mpr ⟨fun j => u j - v j,mem_univ _,?_⟩
    funext i
    simp [L,hu,hv,sub_mul,sum_sub_distrib]
  exact (card_le_card sub).trans (card_image_le.trans (by rw [card_univ,Fintype.card_fun]))

theorem AffineProjection.differences_le [Fintype K] (a : AffineProjection f S)
    (h : ∀ x ∈ A, f x ≠ 0) : (differences K A).card ≤ Fintype.card K ^ S.card := by
  choose L hl he using a
  unfold LinearForm at hl
  choose c b hb using hl
  rw [← Fintype.card_coe S]
  apply difference_bound c (fun i (j : S) => b i j)
  intro x hx
  refine ⟨fun j => bit K j.val x,?_⟩
  intro i
  rw [← he i x (h x hx),hb]
  congr 1
  refine Eq.trans ?_ (sum_attach S (fun j => bit K j x * b i j)).symm
  simp only [bit,ite_mul,one_mul,zero_mul,sum_ite_mem,inter_comm S x]

namespace Boundary

theorem difference_count : (differences F points).card = 31 := by decide

theorem affine_lower [DecidableEq J] (c : I → F) (b : I → J → F)
    (cover : ∀ x ∈ points, ∃ z : J → F, ∀ i, bit F i x = c i + ∑ j, z j * b i j) :
    4 ≤ Fintype.card J := by
  have e := difference_bound c b cover
  rw [difference_count,ZMod.card] at e
  by_contra! h
  have := e.trans (Nat.pow_le_pow_right (by decide : 0 < 3)
    (show Fintype.card J ≤ 3 by omega))
  omega

theorem projection_lower {S : Finset I} (a : AffineProjection table S) : 4 ≤ S.card := by
  have e := a.differences_le (A := points) (by intro x hx; simp [table,hx])
  rw [difference_count,ZMod.card] at e
  by_contra! h
  have := e.trans (Nat.pow_le_pow_right (by decide : 0 < 3) (show S.card ≤ 3 by omega))
  omega

end Boundary

end Mettapedia.Combinatorics.WitnessRigidity
