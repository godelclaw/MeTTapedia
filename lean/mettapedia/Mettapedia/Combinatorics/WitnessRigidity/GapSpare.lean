import Mettapedia.Combinatorics.WitnessRigidity.SkipLoadSurplus
import Mettapedia.Combinatorics.WitnessRigidity.GapCells

/-!
# Charging conflicts supported on vertices left unread
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RereadGap
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipEdge SkipMask SkipSparse SkipLoad
open scoped Classical

noncomputable section

variable {I B : Type*} [Fintype I] [Fintype B]
variable {G : I → I → Prop} {x y z : Bits I} {U F : Finset I}
variable {d : B → Block I} {a c : B} {w m : Bits I → ℝ} {P : Bits I → Prop}
variable {H K : Finset (I × I)} {side : I → Bool} {t : Bool}
variable {h r e ℓ k g D : ℕ}

omit [Fintype B] in
theorem Allows.skipped (h : Allows G g d) (hx : Pass d x) :
    (between G (spare G d x) (spare G d x)).card ≤ g := by
  let y (i) := if i ∈ spare G d x then true else x i
  have hh : Pass d y := by
    intro b
    refine (d b).pass x _ (fun i hi => ?_) (hx b)
    have hn : i ∉ spare G d x := fun h => (in_spare.mp h).1 b hi
    simp [y,hn]
  refine le_trans (card_le_card ?_) (h _ hh)
  rintro ⟨i,j⟩ hij
  obtain ⟨he,h₁,h₂⟩ := mem_between.mp hij
  exact conflict.mpr ⟨he,ite_eq_left h₁,ite_eq_left h₂⟩

omit [Fintype B] in
theorem Allows.spare_size (h : Allows G g d) (hx : Pass d x) (hh : Half G) :
    2 * (spare G d x).card ≤ Fintype.card I + 2*g := by
  let S := spare G d x
  let R := (between G S S).image Prod.fst
  have hr : R.card ≤ g := card_image_le.trans (h.skipped hx)
  have he : 2 * (S \ R).card ≤ Fintype.card I := by
    apply hh
    intro i hi j hj hij
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact hn (mem_image.mpr ⟨(i,j),mem_between.mpr ⟨hij,hi,(mem_sdiff.mp hj).1⟩,rfl⟩)
  have := le_card_sdiff R S
  change 2 * S.card ≤ _
  omega

variable [Nonempty I]

theorem spare_access {C : Type*} {pal : C → Finset (I × I)}
    (hn : Absent G side pal d ℓ x) (hs : Across G side)
    (hg : Sparse G k) (hh : Half G) (hc : Allows G g d) (hx : Pass d x)
    (ha : ∀ a, ((d a).reads x).card ≤ k)
    (hr : 10000 * (repeated d x).card ≤ Fintype.card I)
    (hl : 2 * Fintype.card B ^ 2 * ℓ ≤ Fintype.card I)
    (hw : 10000*g ≤ Fintype.card I) :
    2 * (∑ a, countTo G (pool G d x a) (spare G d x)) ≤ 25 * Fintype.card I := by
  let D := pool G d x
  let K := spare G d x
  have hd : Apart D K := pool_apart _ _ _
  have cap (a) : (D a).card ≤ k := pool_cap (ha a)
  have hu := bad_total hg hd cap
  have hv := sum_le_sum (s := univ) (fun a _ => sum_le_sum (s := univ)
    (fun c _ => loss_bound G D K a c))
  simp only [sum_add_distrib] at hv
  have he : (∑ a, ∑ c, (bad G D K c a).card) = ∑ a, ∑ c, (bad G D K a c).card :=
    sum_comm
  have hs' := candidate_count G D K
  have hp := hn.prune_all hs hx
  have hk := hc.spare_size hx hh
  have ht := reach_count hg hd cap
  unfold D K at *
  omega

omit [Nonempty I] in
theorem live_cost (hc : Allows G g d) (hx : Pass d x) (hg : Sparse G k)
    (ha : ∀ a, ((d a).reads x).card ≤ k) :
    (edges G x).card ≤ 200 * (repeated d x).card +
      ((∑ a, ∑ c, acrossCount G d x a c) + 4 * Fintype.card I +
      2 * ∑ a, countTo G (pool G d x a) (spare G d x)) + g := by
  let U := owned G d x
  let S := spare G d x
  have cover : edges G x ⊆ (touches G (repeated d x) ∪
      (between G U U ∪ (between G U S ∪ between G S U))) ∪ between G S S := by
    intro p hp
    obtain ⟨hp,hi,hj⟩ := mem_filter.mp hp
    have hg := mem_arcs.mp hp
    by_cases hr : p.1 ∈ repeated d x ∨ p.2 ∈ repeated d x
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,hr⟩))
    rw [not_or] at hr
    rcases classify hi hr.1 with h₁|h₁ <;> rcases classify hj hr.2 with h₂|h₂
    · exact mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_between.mpr ⟨hg,h₁,h₂⟩)))
    · exact mem_union_left _ (mem_union_right _ (mem_union_right _
        (mem_union_left _ (mem_between.mpr ⟨hg,h₁,h₂⟩))))
    · exact mem_union_left _ (mem_union_right _ (mem_union_right _
        (mem_union_right _ (mem_between.mpr ⟨hg,h₁,h₂⟩))))
    · exact mem_union_right _ (mem_between.mpr ⟨hg,h₁,h₂⟩)
  refine (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add ?_ (hc.skipped hx)))
  refine (card_union_le _ _).trans (Nat.add_le_add (touch_bound hg _)
    ((card_union_le _ _).trans (Nat.add_le_add (owned_count hg ha) ((card_union_le _ _).trans ?_))))
  change countTo G U S + countTo G S U ≤ _
  rw [reverse hg.sym S,show U = owned G d x from rfl,from_owned,two_mul]

end

end Mettapedia.Combinatorics.WitnessRigidity.RereadGap
