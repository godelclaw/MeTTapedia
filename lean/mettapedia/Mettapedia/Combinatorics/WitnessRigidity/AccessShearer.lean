import Mettapedia.Combinatorics.WitnessRigidity.AccessMean

/-!
# Shearer's inequality for shared distinctions

For each pair of distinct states require a separating question that
can be answered by each of r views individually. Both the question
and the views may depend on the pair. Coordinate projections in an
r-fold cover satisfy this by reading a differing coordinate.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Access.Cover

variable {B X Y : Type*} [Fintype B] [DecidableEq Y] {r : ℕ}

def Distinguishes (v : B → X → Y) (S : Finset X) (r : ℕ) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ (q : X → Bool) (T : Finset B),
    q x ≠ q y ∧ #T = r ∧
    ∀ b ∈ T, ∀ u ∈ S, ∀ w ∈ S, v b u = v b w → q u = q w

omit [Fintype B] in
theorem sizes {g : X → Y} {S : Finset X} {q : X → Bool}
    (h : ∀ u ∈ S, ∀ w ∈ S, g u = g w → q u = q w) :
    ∑ z ∈ S.image q, #((S.filter (fun x => q x = z)).image g) ≤ #(S.image g) := by
  let W z := (S.filter (fun x => q x = z)).image g
  have dis : (↑(S.image q) : Set Bool).PairwiseDisjoint W := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro a ai aj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ai
    obtain ⟨y,hy,e⟩ := mem_image.mp aj
    obtain ⟨sx,ex⟩ := mem_filter.mp hx
    obtain ⟨sy,ey⟩ := mem_filter.mp hy
    exact ne (ex.symm.trans ((h _ sx _ sy e.symm).trans ey))
  rw [← card_biUnion dis]
  exact card_le_card (biUnion_subset.mpr fun _ _ => image_mono _ (filter_subset _ _))

theorem shearer {v : B → X → Y} {S : Finset X}
    (pos : 0 < r) (disc : Distinguishes v S r) :
    #S^r ≤ ∏ b, #(S.image (v b)) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases empty : S = ∅
    · simp [empty,zero_pow pos.ne']
    have live := nonempty_iff_ne_empty.mpr empty
    have big (b) : 0 < #(S.image (v b)) := card_pos.mpr (live.image _)
    by_cases one : #S ≤ 1
    · exact (Nat.pow_le_pow_left one r).trans (by
        rw [one_pow]
        exact prod_pos fun b _ => big b)
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (lt_of_not_ge one)
    obtain ⟨q,T,qne,eq,read⟩ := disc x hx y hy ne
    let W z := S.filter fun x => q x = z
    let a b z := #((W z).image (v b))
    let c b := #(S.image (v b))
    have cover : ∑ z ∈ S.image q, #(W z) = #S := by
      unfold W
      rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem]
      exact fun _ h => mem_image_of_mem _ h
    obtain ⟨z,hz,le⟩ := slice (eq ▸ pos) (live.image q) a (fun z => #(W z)) c (#S)
      (fun b _ => big b) (fun b hb => sizes (read b hb)) (card_pos.mpr live) cover
    rw [eq] at le
    have sub : W z ⊂ S := by
      apply filter_ssubset.mpr
      by_cases e : q x = z
      · exact ⟨y,hy,fun h => qne (e.trans h.symm)⟩
      exact ⟨x,hx,e⟩
    have prior : #(W z)^r ≤ ∏ b, a b z := by
      apply ih _ sub
      intro u hu w hw h
      obtain ⟨f,U,no,sz,det⟩ := disc u (sub.1 hu) w (sub.1 hw) h
      exact ⟨f,U,no,sz,fun b hb _ u _ w => det b hb _ (sub.1 u) _ (sub.1 w)⟩
    have bound : ∏ b ∈ univ \ T, a b z ≤ ∏ b ∈ univ \ T, c b :=
      prod_le_prod' fun _ _ => card_le_card (image_mono _ sub.1)
    have nz : 0 < #(W z) := by
      obtain ⟨u,hu,qu⟩ := mem_image.mp hz
      exact card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,qu⟩⟩
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (n := r) nz)
    rw [mul_comm,← prod_sdiff (f := c) (subset_univ T),mul_assoc]
    refine le_trans (Nat.mul_le_mul_right _ prior) ?_
    rw [← prod_sdiff (f := fun b => a b z) (subset_univ T),mul_assoc]
    exact Nat.mul_le_mul bound le

end Mettapedia.Combinatorics.WitnessRigidity.Access.Cover
