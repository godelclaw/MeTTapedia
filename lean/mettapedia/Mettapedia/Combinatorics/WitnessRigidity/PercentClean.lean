import Mettapedia.Combinatorics.WitnessRigidity.PercentMarks

/-!
# A lower bound for cleaned mass without conditioning on selection
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass RereadGap
open scoped Classical

noncomputable section

variable {I A B J : Type*}
variable {L : Reader I A} {R : Reader I B} {E : A → B → Prop} {edge : I → I → Prop}
variable {p : Bits I → A} {s : Bits I → B} {w m : Bits I → ℝ}
variable {x y z : Bits I} {a : A} {b : B}
variable {u v : J → I} {r : ℕ} {t : ℝ}

variable [Fintype I] [Fintype J]

/-- First enlarge a transcript pair to its entire cylinder. The selected
family can itself have no cleaned points in this cylinder. -/
theorem cleaning (hm : Distribution m) (ht : 0 ≤ t) (hl : t ≤ 1)
    (he : ∀ j, ExtendsZero m (u j) (v j) t)
    (ha : Matching edge L R (p x) (s x) u v) (hg : Guard L R E u v r)
    (hx : Paired L R p s x) (h₀ : ∀ j, x (u j) = false ∧ x (v j) = false)
    (hy : Paired L R p s y) (hc : Cross E p s x y)
    (hp : ∀ z, Fits L (p y) z → p z = p y) (hs : ∀ z, Fits R (s y) z → s z = s y) :
    (1-t)^(2*r) * cyl m y (L.reads (p y) ∪ R.reads (s y)) ≤
      ∑ z ∈ (univ.filter (Clean L R E p s u v)).filter
        (fun z => (p z,s z) = (p y,s y)), m z := by
  let S := L.reads (p y) ∪ R.reads (s y)
  let T := marks L R (p y) (s y) u v
  let Z := endsOf u v T
  let f (i : I) := if i ∈ Z then false else y i
  have hf (i) (hi : i ∈ Z) : f i = false := ite_eq_left hi
  have hh (i) (hi : i ∈ S) : f i = y i := by
    by_cases hz : i ∈ Z
    · exact (hf i hz).trans (observed_empty ha hg hc hx hy h₀ i hz hi).symm
    · exact ite_eq_right hz
  have eq : cyl m y S = cyl m f S := by
    have hu (z) : Agrees y z S ↔ Agrees f z S :=
      forall_congr' fun i => forall_congr' fun hi => by rw [hh i hi]
    simp only [cyl,hu]
  have hor (j) (hj : j ∈ T) : u j ∈ S ∨ v j ∈ S :=
    (mem_filter.mp hj).2.symm.imp (mem_union_right _) (mem_union_left _)
  rw [eq]
  refine le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (sub_nonneg.mpr hl) (by linarith : 1-t ≤ 1) (marked_count ha hg hc))
    (cyl_pos hm _ _)) ((many_zeros he hl T hor hf).trans ?_)
  rw [sum_filter,sum_filter]
  apply sum_le_sum
  intro z _
  by_cases hz : Agrees f z (S ∪ Z)
  · have hs' (i) (hi : i ∈ S) : z i = y i := (hz i (mem_union_left _ hi)).trans (hh i hi)
    have h₁ : Fits L (p y) z := fun i hi => (hs' i (mem_union_left _ hi)).trans (hy.1 i hi)
    have h₂ : Fits R (s y) z := fun i hi => (hs' i (mem_union_right _ hi)).trans (hy.2 i hi)
    have hz' : Clean L R E p s u v z := by
      refine ⟨⟨_,(hp z h₁).symm ▸ hc.2⟩,⟨_,(hs z h₂).symm ▸ hc.1⟩,?_,?_⟩
      · rw [Paired,hp z h₁,hs z h₂]
        exact ⟨h₁,h₂⟩
      · rw [hp z h₁,hs z h₂]
        intro j hj
        have hmem : u j ∈ Z ∧ v j ∈ Z :=
          ends_mem (mem_filter.mpr ⟨mem_univ _,hj⟩ : j ∈ T)
        exact ⟨(hz _ (mem_union_right _ hmem.1)).trans (hf _ hmem.1),
          (hz _ (mem_union_right _ hmem.2)).trans (hf _ hmem.2)⟩
    rw [ite_eq_left hz,ite_eq_left hz',ite_eq_left (Prod.ext (hp z h₁) (hs z h₂))]
  · rw [ite_eq_right hz]
    split_ifs <;> first | exact hm.pos _ | exact le_rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
