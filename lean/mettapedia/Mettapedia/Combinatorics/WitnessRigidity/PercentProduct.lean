import Mettapedia.Combinatorics.WitnessRigidity.CrossReadSavings
import Mettapedia.Combinatorics.WitnessRigidity.PercentRatio

/-!
# The charge counts endpoints on the released edges alone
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
variable {i j : I} {S T : Finset I}

variable [Fintype J]

def seenByBoth (u : J → I) (S T : Finset I) := univ.filter fun k => u k ∈ S ∩ T

theorem cost_product (u : J → I) (S T : Finset I) (t : ℝ) :
    (1-t)^(seenByBoth u S T).card = ∏ j, zeroPrice t S T (u j) := by
  rw [← prod_const,seenByBoth,prod_filter]
  rfl

theorem footprint (hd : Pairs u v) (S T : Finset I) :
    (seenByBoth u S T).card + (seenByBoth v S T).card =
      ((S ∩ T) ∩ endsOf u v univ).card := by
  have he : ((S ∩ T) ∩ endsOf u v univ) =
      (seenByBoth u S T).image u ∪ (seenByBoth v S T).image v := by
    ext i
    simp [endsOf,seenByBoth]
    constructor
    · rintro ⟨hs,ht,j,rfl|rfl⟩
      · exact Or.inl ⟨j,⟨hs,ht⟩,rfl⟩
      · exact Or.inr ⟨j,⟨hs,ht⟩,rfl⟩
    · rintro (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)
      · exact ⟨hj.1,hj.2,j,Or.inl rfl⟩
      · exact ⟨hj.1,hj.2,j,Or.inr rfl⟩
  have hh : Disjoint ((seenByBoth u S T).image u) ((seenByBoth v S T).image v) := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    obtain ⟨k,_,he⟩ := mem_image.mp hj
    exact hd.2.2 _ _ he.symm
  rw [he,card_union_of_disjoint hh,card_image_of_injective _ hd.1,
    card_image_of_injective _ hd.2.1]

theorem local_nonneg (ht : 0 ≤ t) (hl : t ≤ 1) (x : Bits I) (i j : I) (S : Finset I) :
    0 ≤ localMass t x i j S := by
  have := sub_nonneg.mpr hl
  unfold localMass marginal
  split_ifs <;> positivity

variable [Fintype I]

theorem edge_product (hm : Distribution m)
    (ht : 0 ≤ t) (hl : t < 1) (hx : m x ≠ 0)
    (hd : Pairs u v) (he : ∀ k, Isolated m (u k) (v k) t)
    (hf : FrozenOff m x (S ∪ T) univ u v)
    (hg : ∀ k, sharedAt S T (u k) (v k) → x (u k) = false ∧ x (v k) = false) :
    (1-t)^((S ∩ T) ∩ endsOf u v univ).card * cyl m x (S ∪ T) ≤
      (1+t)^(activeEdges u v x S T).card * (cyl m x S * cyl m x T) := by
  have hs : FrozenOff m x S univ u v :=
    fun y hy i hi => hf y hy i (mem_union_left _ hi)
  have hr : FrozenOff m x T univ u v :=
    fun y hy i hi => hf y hy i (mem_union_right _ hi)
  rw [hd.edgeProduct hm he hf,hd.edgeProduct hm he hs,hd.edgeProduct hm he hr,
    ← footprint hd,pow_add,cost_product,cost_product,← prod_const,activeEdges,prod_filter]
  simp only [← prod_mul_distrib]
  apply prod_le_prod₀
  · intro j _
    have hp (i) : 0 ≤ zeroPrice t S T i := by
      unfold zeroPrice
      split <;> linarith
    exact mul_nonneg (mul_nonneg (hp _) (hp _)) (local_nonneg ht hl.le _ _ _ _)
  · exact fun k _ => edge_mass ht hl ((he k).support hm hx) (hg k)

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
