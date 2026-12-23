import Mettapedia.Combinatorics.WitnessRigidity.PairedTransportNeighborhood
import Mettapedia.Combinatorics.WitnessRigidity.PairedTransportPartial

/-!
# Uniform tests on a set of centers and a set of leaves
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PairedTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport
open scoped Classical


variable {I X : Type*} [Fintype I] [Fintype X]

def group (a v : Finset X) : Finset (Bool × X) :=
  a.image (Prod.mk false) ∪ v.image (Prod.mk true)

omit [Fintype X] in
theorem in_group (a v : Finset X) (x : X) :
    ((false,x) ∈ group a v ↔ x ∈ a) ∧ ((true,x) ∈ group a v ↔ x ∈ v) := by
  simp [group]

omit [Fintype X] in
theorem group_size (a v : Finset X) : (group a v).card = a.card + v.card := by
  have hd : Disjoint (a.image (Prod.mk false)) (v.image (Prod.mk true)) := by
    refine disjoint_left.mpr ?_
    rintro z hz hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    simp at hv
  have hi (b : Bool) : Function.Injective (Prod.mk b : X → Bool × X) :=
    fun _ _ he => congrArg Prod.snd he
  rw [group,card_union_of_disjoint hd,card_image_of_injective _ (hi _),
    card_image_of_injective _ (hi _)]

variable {σ : Palette I X} {a b u v : Finset X}

theorem one_reading (hs : (group a v).Nonempty) (ht : (group a v).card = (group b u).card)
    (hu : nb σ a ⊆ u) (hv : nb σ b ⊆ v) (i : I) :
    ((group a v).card : ℝ) * value (uniform (group a v)) (uniform (group b u)) (views σ i) ≤
      ((group a v).card : ℝ) - (a.card + (b.card : ℝ)) := by
  let c := group a (b.image (σ i))
  have hi : c ⊆ group a v := by
    rintro ⟨d,x⟩ hx
    cases d
    · exact (in_group _ _ _).1.mpr ((in_group _ _ _).1.mp hx)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ((in_group _ _ _).2.mp hx)
    exact (in_group _ _ _).2.mpr (hv (mem_nb _ hy i))
  have hj : c.image (mirror σ i) ⊆ group b u := by
    apply image_subset_iff.mpr
    rintro ⟨d,x⟩ hx
    cases d
    · exact (in_group _ _ _).2.mpr (hu (mem_nb _ ((in_group _ _ _).1.mp hx) i))
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ((in_group _ _ _).2.mp hx)
    simpa [mirror,across] using (in_group b u y).1.mpr hy
  have hf (x : Bool × X) (_ : x ∈ c) : views σ i x (mirror σ i x) = 0 := by
    simp [views,miss,two_points]
  have hh := partial_match hs ht hi (mirror σ i) (by
    convert hj using 1
    congr 1
    exact Subsingleton.elim _ _) (d := views σ i) (unit_miss _ _) hf
  simpa [views,c,group_size,card_image_of_injective _ (σ i).injective] using hh

def center (x : Bool × X) : ℝ := if x.1 then 0 else 1

theorem centers (a v : Finset X) :
    ((group a v).card : ℝ) * mean (uniform (group a v)) center = (a.card : ℝ) := by
  by_cases hn : (group a v).Nonempty
  · have hh (p : Bool × X → ℝ) (t : ℝ) : t * mean p center = mean (t • p) center := by
      simp [mean,mul_sum,mul_assoc]
    rw [hh,uniform_scale _ hn]
    simp [mean,mark,Fintype.sum_prod_type,center,(in_group a v _).1]
  have he := not_nonempty_iff_eq_empty.mp hn
  have hz : a.card + v.card = 0 := by rw [← group_size,he,card_empty]
  rw [he,card_empty,show a.card = 0 by omega]
  simp

end Mettapedia.Combinatorics.WitnessRigidity.PairedTransport
