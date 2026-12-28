import Mettapedia.Combinatorics.WitnessRigidity.SkipLoadCross

/-!
# Partitioning every live edge using the actual read sets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipLoad
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask SkipSparse
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {A K T V W : Finset I} {p : I × I} {i j : I} {k : ℕ}
variable [Fintype I]
variable {D : B → Finset I} {a c : B}
variable [Fintype B]
variable {x : Bits I} {d : B → Block I} {side : I → Bool} {t : Bool}

def owned (G : I → I → Prop) (d : B → Block I) (x : Bits I) := univ.biUnion (pool G d x)

omit [Fintype I] in
theorem Apart.pairwise (hd : Apart D K) :
    Set.PairwiseDisjoint (univ : Finset B) D := by
  intro a _ c _ hn
  exact disjoint_left.mpr fun _ hi hj => hn (hd.unique hi hj)

theorem from_owned (G : I → I → Prop) (d : B → Block I) (x : Bits I) (T : Finset I) :
    countTo G (owned G d x) T = ∑ a, countTo G (pool G d x a) T := by
  rw [from_vertex,owned,sum_biUnion (Apart.pairwise (pool_apart G d x))]
  simp_rw [from_vertex]

theorem between_owned (hg : Sparse G k) (d : B → Block I) (x : Bits I) :
    countTo G (owned G d x) (owned G d x) =
      ∑ a, ∑ c, countTo G (pool G d x a) (pool G d x c) := by
  rw [from_owned]
  refine sum_congr rfl fun a _ => ?_
  rw [reverse hg.sym,from_owned]
  exact sum_congr rfl fun _ _ => reverse hg.sym _ _

theorem owned_count (hg : Sparse G k) (ha : ∀ a, ((d a).reads x).card ≤ k) :
    countTo G (owned G d x) (owned G d x) ≤
      (∑ a, ∑ c, acrossCount G d x a c) + 4 * Fintype.card I := by
  have he (a c : B) : countTo G (pool G d x a) (pool G d x c) =
      acrossCount G d x a c + if a = c then countTo G (pool G d x a) (pool G d x a) else 0 := by
    by_cases h : a = c <;> simp [h,acrossCount]
  rw [between_owned hg]
  conv_lhs => arg 2;ext a;arg 2;ext c;rw [he a c]
  simp only [sum_add_distrib]
  simp only [sum_ite_eq,mem_univ,ite_true]
  have hh := sum_le_sum (s := univ) (fun a _ => hg.internal (pool_cap (G := G) (ha a)))
  rw [← mul_sum] at hh
  exact Nat.add_le_add_left (hh.trans (Nat.mul_le_mul_left _ (pool_apart G d x).total)) _

theorem classify (hi : Live G x i) (hn : i ∉ repeated d x) :
    i ∈ owned G d x ∨ i ∈ spare G d x := by
  by_cases hh : Skip d x i
  · exact Or.inr (in_spare.mpr ⟨hh,hi⟩)
  · unfold Skip at hh
    push Not at hh
    obtain ⟨a,ha⟩ := hh
    exact Or.inl (mem_biUnion.mpr ⟨a,mem_univ _,in_pool.mpr ⟨exclusive hn ha,hi⟩⟩)

theorem live_cover (hc : Correct G d) (hx : Pass d x) :
    edges G x ⊆ touches G (repeated d x) ∪
      (between G (owned G d x) (owned G d x) ∪
      (between G (owned G d x) (spare G d x) ∪ between G (spare G d x) (owned G d x))) := by
  intro p hp
  obtain ⟨hp,hi,hj⟩ := mem_filter.mp hp
  have hg := mem_arcs.mp hp
  by_cases hr : p.1 ∈ repeated d x ∨ p.2 ∈ repeated d x
  · exact mem_union_left _ (mem_filter.mpr ⟨hp,hr⟩)
  rw [not_or] at hr
  apply mem_union_right
  rcases classify hi hr.1 with h₁|h₁ <;> rcases classify hj hr.2 with h₂|h₂
  · exact mem_union_left _ (mem_between.mpr ⟨hg,h₁,h₂⟩)
  · exact mem_union_right _ (mem_union_left _ (mem_between.mpr ⟨hg,h₁,h₂⟩))
  · exact mem_union_right _ (mem_union_right _ (mem_between.mpr ⟨hg,h₁,h₂⟩))
  · exact (no_skip_edge hc hx (in_spare.mp h₁).1 (in_spare.mp h₂).1 hg).elim

theorem live_bound (hc : Correct G d) (hx : Pass d x) (hg : Sparse G k)
    (ha : ∀ a, ((d a).reads x).card ≤ k) :
    (edges G x).card ≤ 200 * (repeated d x).card +
      ((∑ a, ∑ c, acrossCount G d x a c) + 4 * Fintype.card I +
      2 * ∑ a, countTo G (pool G d x a) (spare G d x)) := by
  refine (card_le_card (live_cover hc hx)).trans ((card_union_le _ _).trans
    (Nat.add_le_add (touch_bound hg _) ((card_union_le _ _).trans
      (Nat.add_le_add (owned_count hg ha) ((card_union_le _ _).trans ?_)))))
  change countTo G _ _ + countTo G _ _ ≤ _
  rw [reverse hg.sym (spare G d x),from_owned,two_mul]

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipLoad
