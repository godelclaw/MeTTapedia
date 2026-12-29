import Mettapedia.Combinatorics.WitnessRigidity.PercentPruned

/-!
# Live edge census and shared-site accounting by observable category
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipEdge SkipSparse SkipLoad
open scoped Classical

noncomputable section

variable {I B : Type*} [Fintype I] [Fintype B] {G : I → I → Prop} {k : ℕ}
variable {A K T S : Finset I} {D : B → Finset I} {i j : I} {p : I × I}
variable {d : B → Block I} {x : Bits I} {side : I → Bool} {a c : B} {t : Bool}

def liveGroup (G : I → I → Prop) (x : Bits I) (S : Finset I) := S.filter (Live G x)

def otherGroup (G : I → I → Prop) (x : Bits I) (S : Finset I) := S.filter (fun i => ¬ Live G x i)

omit [Fintype I] [Fintype B] in
theorem live_split (G : I → I → Prop) (x : Bits I) (S : Finset I) :
    (liveGroup G x S).card + (otherGroup G x S).card = S.card :=
  card_filter_add_card_filter_not ..

theorem each_twice (d : B → Block I) (x : Bits I) (P : I → Prop) [DecidablePred P] :
    (∑ a, ∑ c, ((twiceIn d x a c).filter P).card) ≤
      2 * ((repeated d x).filter P).card := by
  let f (p : B × B) := (twiceIn d x p.1 p.2).filter P
  have hh := double_count f ((repeated d x).filter P) (fun _ _ hi =>
    mem_filter.mpr ⟨twice_sub _ _ _ _ (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
  rw [Fintype.sum_prod_type] at hh
  have ht (i : I) : (univ.filter fun p => i ∈ f p).card ≤ 2 := by
    refine le_trans (card_le_card ?_) (two_only d x i)
    intro p hp
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp hp).2).1⟩
  exact hh.trans_le ((sum_le_sum (s := (repeated d x).filter P) (fun i _ => ht i)).trans_eq
    (by simp [mul_comm]))

theorem refined_cover (hc : Correct G d) (hx : Pass d x) :
    edges G x ⊆ touches G (liveGroup G x (repeated d x)) ∪
      (between G (owned G d x) (owned G d x) ∪
      (between G (owned G d x) (spare G d x) ∪ between G (spare G d x) (owned G d x))) := by
  intro p hp
  rcases mem_union.mp (live_cover hc hx hp) with hr|hr
  · obtain ⟨he,h₁,h₂⟩ := mem_filter.mp hp
    exact mem_union_left _ (mem_filter.mpr ⟨he,(mem_filter.mp hr).2.imp
      (fun hi => mem_filter.mpr ⟨hi,h₁⟩) (fun hi => mem_filter.mpr ⟨hi,h₂⟩)⟩)
  · exact mem_union_right _ hr

variable [Nonempty I]

theorem census_pools (hg : Sparse G k) (halfG : Half G)
    (hc : Correct G d) (hx : Pass d x) (ha : ∀ a, (pool G d x a).card ≤ k) :
    3400 * (edges G x).card ≤ 680000 * (liveGroup G x (repeated d x)).card +
      3400 * (∑ a, ∑ c, acrossCount G d x a c) +
      100 * (∑ a, ∑ c, armCount G d x a c) + 66768 * Fintype.card I := by
  have hh : (edges G x).card ≤ 200 * (liveGroup G x (repeated d x)).card +
      (countTo G (owned G d x) (owned G d x) + 2 * countTo G (owned G d x) (spare G d x)) := by
    refine (card_le_card (refined_cover hc hx)).trans ((card_union_le _ _).trans
      (Nat.add_le_add (touch_bound hg _) ((card_union_le _ _).trans
        (Nat.add_le_add le_rfl ((card_union_le _ _).trans ?_)))))
    change countTo G _ _ + countTo G _ _ ≤ _
    rw [reverse hg.sym (spare G d x),two_mul]
  have hu := pruned_owned_pools hg halfG hc hx ha
  omega

theorem census (hg : Sparse G k) (halfG : Half G)
    (hc : Correct G d) (hx : Pass d x) (ha : ∀ a, ((d a).reads x).card ≤ k) :
    3400 * (edges G x).card ≤ 680000 * (liveGroup G x (repeated d x)).card +
      3400 * (∑ a, ∑ c, acrossCount G d x a c) +
      100 * (∑ a, ∑ c, armCount G d x a c) + 66768 * Fintype.card I :=
  census_pools hg halfG hc hx (fun a => pool_cap (ha a))

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
