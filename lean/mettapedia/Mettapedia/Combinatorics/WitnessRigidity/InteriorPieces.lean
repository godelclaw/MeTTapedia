import Mettapedia.Combinatorics.WitnessRigidity.InteriorRounding

/-!
# Each bit splits into two small events below twice minimum
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


theorem pivot_of_side (lower : Vanishes f (n+1)) (both : 0 < weight (cut F i b f))
    (low : weight (cut F i b f) < 2*2^n) :
    ∃ Y, i ∉ Y ∧ Y.card = n ∧ Pivot f (insert i Y) := by
  obtain ⟨Y,p,z⟩ := pivot_exact (order lower i b) both low
  rw [Nat.add_sub_cancel] at z
  have hi : i ∉ Y := by
    intro hy
    have v := p.face_ne (singleton_subset_iff.mpr hy)
    have w := p.detects
    cases b
    · apply v
      exact sum_eq_zero fun x hx => by
        have := mem_inter.mp ((mem_filter.mp hx).2.symm ▸ (mem_singleton_self i) :
          i ∈ x ∩ Y)
        simp [cut_apply,onSide,this.1]
    · apply w
      exact sum_eq_zero fun x hx => by
        have : i ∉ x := fun a => by
          have t := mem_inter.mpr ⟨a,hy⟩
          rw [(mem_filter.mp hx).2] at t
          exact notMem_empty _ t
        simp [cut_apply,onSide,this]
  refine ⟨Y,hi,z,⟨by rw [card_insert_of_notMem hi,z]; exact lower,?_⟩⟩
  have w := p.detects
  rw [cut_face f hi,ite_eq_right (notMem_empty i)] at w
  have e := lower.constant (by rw [card_insert_of_notMem hi,z])
    (show (if b then insert i ∅ else (∅ : Finset ι)) ⊆ insert i Y by cases b <;> simp)
  intro k
  rw [k] at e
  exact w ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))

def SmallPiece (f : Finset ι → F) (n : ℕ) (g : Finset ι → F) :=
  LinearForm g ∧ (∀ x, f x ≠ 0 → g x = 0 ∨ g x = 1) ∧ 4 * weight (f*g) < 7 * 2^n

omit [DecidableEq ι] in
theorem Piece.small (a : Piece f n g) : SmallPiece f n g :=
  ⟨a.1,a.2.1,by have := a.2.2; have : 0 < 2^n := pow_pos (by decide) _; omega⟩

theorem single_piece (low : 4*weight (cut F i b f) < 7*2^n) :
    ∃ u v, SmallPiece f n u ∧ SmallPiece f n v ∧ side i b = u+v := by
  refine ⟨side i b,_,⟨cut_form ..,?_,by rwa [side_rule]⟩,(piece_zero f n).small,(add_zero _).symm⟩
  intro x _
  unfold side
  split <;> simp

theorem round_or_small (p : Pivot f (insert i Y)) (hi : i ∉ Y) (nn : 0 < Y.card)
    (low : weight (cut F i b f) < 2*2^Y.card)
    (total : weight f < 2*2^(insert i Y).card)
    (small : rank (cut F i b f) Y ≤ 3) (big : 4 ≤ rank f (insert i Y)) :
    ∃ c u v, SmallPiece f Y.card u ∧ SmallPiece f Y.card v ∧ side i c = u+v := by
  by_cases a : 4*weight (cut F i b f) < 7*2^Y.card
  · exact ⟨b,single_piece a⟩
  have x := branch_pivot p hi b
  have y := branch_pivot p hi (!b)
  have z := filtered x small
  have near := charge_order.mpr low
  have v := z.trans_lt near
  norm_cast at v
  have t := lost_le p hi (!b)
  rw [Bool.not_not] at t
  have t3 : 3 ≤ rank (cut F i (!b) f) Y := by
    by_contra! no
    have d := tariff_mono (show 2 ≤ high (cut F i b f) Y by omega)
    rw [tariff_small (by decide)] at d
    norm_num at d
    linarith [at_high x]
  have pay : (3:ℚ) ≤ charge Y.card (weight (cut F i b f)) := by
    rw [charge_le]
    norm_cast
    omega
  have pay' : charge Y.card (weight (cut F i (!b) f)) < 5 := by
    linarith [charge_split f hi b, charge_order.mpr total]
  have s3 : 3 ≤ rank (cut F i b f) Y := by
    by_contra! no
    have q := lost_le p hi b
    have d := small_charge y t3 (a := 2) (by omega) (by decide)
    norm_num at d
    linarith
  obtain ⟨u,v',a',c',e⟩ := wide_split p hi nn small big (b := b) (by omega) pay'
  exact ⟨!b,_,_,a'.small,c'.small,e⟩

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
