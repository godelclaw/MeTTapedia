import Mettapedia.Combinatorics.WitnessRigidity.BoundaryPieces
import Mettapedia.Combinatorics.WitnessRigidity.BoundaryRaised

/-!
# Every physical bit is a sum of two small affine indicators up to a flip
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


theorem First.wide (h : First f n r) (p : Pivot f (insert i Y)) (hi : i ∉ Y)
    (e : Y.card = n) (w : Tight (cut F i b f) n s) (a : s+1 = r) :
    ∃ u v, Piece f n u ∧ Piece f n v ∧ side i (!b) = u+v := by
  subst n r
  have x := branch_pivot p hi b
  have y := branch_pivot p hi (!b)
  have r := h.rank_eq p (card_insert_of_notMem hi)
  have large := h.big
  have dim : 1+Y.card+4 ≤ finrank F (readings (cut F i (!b) f)) := by
    rw [dimension y]
    have rr := (w.full_other p hi).trans r
    unfold rank at rr
    omega
  have sz := charge_split f hi b
  rw [card_insert_of_notMem hi,w.eq,h.eq,tariff_step (by omega)] at sz
  have size := charge_four.mp (show charge Y.card (weight (cut F i (!b) f)) = 4 by linarith)
  have a := child_rank p hi b
  rw [r,w.rank_eq x rfl] at a
  obtain ⟨u,⟨mem,k⟩,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.finrank_eq_zero.mpr
      (show loss (residualSpace f (insert i Y)) i b ≠ 0 by omega))
  obtain ⟨g,d,rfl⟩ := full f _ u mem
  have z := LinearMap.mem_ker.mp k
  have eq := alive z
  rw [cut_mul] at eq z
  have o := (full f _).order p
  rw [card_insert_of_notMem hi,Nat.add_sub_cancel] at o
  exact split_binary y size dim (branch_centered d hi _) (eq.trans_ne ne)
    (by rw [eq]; exact o mem) (by rwa [Bool.not_not])

theorem First.pieces (h : First f n r) (big : 3 ≤ n) (i : ι) :
    ∃ b u v, Piece f n u ∧ Piece f n v ∧ side i b = u+v := by
  by_cases both : ∀ b, 0 < weight (cut F i b f)
  · obtain ⟨Y,hi,e,p⟩ := h.moving i both
    obtain ⟨b,s,w,hb⟩ := h.dichotomy p hi e big
    rcases hb with z|a
    · have lo := w.eq
      rw [z,tariff_small (by decide),Nat.cast_zero,charge_zero] at lo
      exact ⟨b,_,_,piece_side lo.le,piece_zero f n,(add_zero _).symm⟩
    exact ⟨!b,h.wide p hi e w a⟩
  push Not at both
  obtain ⟨b,lo⟩ := both
  exact ⟨b,_,_,piece_side (i := i) (b := b) (lo.trans (Nat.zero_le _)),piece_zero f n,(add_zero _).symm⟩

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
