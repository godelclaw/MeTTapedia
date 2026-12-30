import Mettapedia.Combinatorics.WitnessRigidity.ArrayDesignSplit

/-!
# A regular supply of blocks with prescribed role counts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
open Finset
open scoped Classical

noncomputable section

variable {F I J : Type} [Field F] [Fintype F]
variable {A C T U : Finset F} {x y a b u t : F}
variable {p q r n m d e k l v : ℕ} {S : Finset I}
variable {G : Type} [Fintype J] {B R : Finset I}


def Copies.blocks [LinearOrder I] {P : J → I → G} (hd : Disjoint B R)
    (h : Copies (B ∪ R) (edges B R) l P) :
    Schedule G J B.card R.card l where
  core t := B.image (P t)
  outer t := R.image (P t)
  width t := card_image_of_injOn <| (h.inj t).mono
    (fun _ hx => mem_union_left _ hx)
  depth t := card_image_of_injOn <| (h.inj t).mono
    (fun _ hx => mem_union_right _ hx)
  disjoint t := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨i,hi,he⟩ := mem_image.mp hx
    obtain ⟨j,hj,hf⟩ := mem_image.mp hy
    have hij := h.inj t (mem_union_left R hi) (mem_union_right B hj) (he.trans hf.symm)
    exact disjoint_left.mp hd hi (hij.symm ▸ hj)
  cores := h.roles B subset_union_left
  frequency := h.roles R subset_union_right
  meets x y hxy := by
    obtain ⟨t,i,j,he,ht⟩ := h.covers x y hxy
    obtain ⟨hi,hj⟩ := edge_mem he
    have hu : P t i ∈ B.image (P t) := mem_image_of_mem _ hi
    have hv : P t j ∈ B.image (P t) ∪ R.image (P t) := by
      rw [← image_union]
      exact mem_image_of_mem _ (mem_union.mpr (hj.imp And.left id))
    refine ⟨t,?_⟩
    rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl ⟨hu,hv⟩
    · exact Or.inr ⟨hu,hv⟩

def twice (b r : ℕ) := 2 * (b.choose 2 + b*r)

theorem twice_eq (b r : ℕ) : twice b r = b*(b-1) + 2*b*r := by
  rw [twice,mul_add,← mul_assoc,Nat.choose_two_right]
  have h : 2 ∣ b*(b-1) := by
    rcases Nat.even_or_odd b with h|h
    · exact dvd_mul_of_dvd_left h.two_dvd _
    · obtain ⟨j,rfl⟩ := h
      rw [Nat.add_sub_cancel]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rw [Nat.mul_div_cancel' h]

theorem schedules {b : ℕ} (hb : 0 < b) (hr : 0 < r) (n : ℕ) :
    ∃ (p l : ℕ) (_ : Fact p.Prime), n < p ∧ 0 < l ∧ p = twice b r*l+1 ∧
      Nonempty (Schedule (ZMod p) (ZMod p × Fin l) b r l) := by
  let B := range b
  let R := Ico b (b+r)
  have hd : Disjoint B R := disjoint_left.mpr fun i hi hj =>
    (mem_range.mp hi).not_ge (mem_Ico.mp hj).1
  have hc : B.card = b := card_range b
  have hw : R.card = r := by simp [R]
  have he := edges_card hd
  rw [hc,hw] at he
  have hpos : 0 < (edges B R).card := by rw [he]; positivity
  obtain ⟨p,l,fp,hp,hl,hq,P,h⟩ := (edges_simple hd).large hpos n
  refine ⟨p,l,fp,hp,hl,?_,?_⟩
  · rw [hq,he,twice]
    ring
  · have hh := h.blocks hd
    rw [hc,hw] at hh
    exact ⟨hh⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
