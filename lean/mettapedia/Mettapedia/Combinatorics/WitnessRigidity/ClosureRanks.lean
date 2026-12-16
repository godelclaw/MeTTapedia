import Mettapedia.Combinatorics.WitnessRigidity.LayerRanks

/-!
# A rank test for every target and degree on the same grids

For a fixed set of input layers each grid and its selected rows
are independent of the target and degree bound. Only the degree
cutoff and the rows being tested depend on the query.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LayerClosure

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  {n d j q : ℕ} {E : Set ℕ} {f : Finset ι → K}

variable {p s : ℕ}

theorem cube_detect (h : Detect (cube K 1 n) d E j) :
    Separates K (Fin n) d E j := by
  obtain ⟨c,hc,z,x,hx,ne⟩ := h
  simp only [cube,boolean,one_mul] at z hx
  exact ⟨_,bounded_degree hc,z,x,hx,ne⟩

theorem box_detect [Fact p.Prime] [CharP K p] (h : Detect (box K p n) d E j) :
    Separates K (Fin n) d E j :=
  cube_detect ((Grid.factor K p 1 n).detect h)

theorem lift_pairs (p : ℕ) [Fact p.Prime] [CharP K p]
    (hd : s ≤ d) (hj : s ≤ j) (hn : j+s ≤ n)
    (h : Separates K (Fin (n-2*s)) (d-s) (shift E s) (j-s)) :
    Witness K p n d E j := by
  induction s generalizing d j n E with
  | zero =>
    simp only [Nat.mul_zero,Nat.sub_zero,shift_zero] at h
    exact h.witness p (Fintype.card_fin _)
  | succ s ih =>
    refine Witness.step (by omega) (by omega) (by omega)
      (ih (by omega) (by omega) (by omega) ?_)
    rwa [shift_once,show n-2-2*s = n-2*(s+1) by omega,show d-1-s = d-(s+1) by omega,
      show j-1-s = j-(s+1) by omega]

/-- Every grid separator, including a nonconstant one on the target
layer, lifts to a separator at the original degree bound. -/
theorem lift_box (p : ℕ) [Fact p.Prime] [CharP K p] (card : Fintype.card ι = n)
    (hd : s ≤ d) (hj : s ≤ j) (hn : j+s ≤ n)
    (h : Detect (box K p (n-2*s)) (d-s) (shift E s) (j-s)) :
    Separates K ι d E j :=
  (lift_pairs p hd hj hn (box_detect h)).separates card

theorem witness_iff_ranks [Fact p.Prime] [CharP K p] :
    Witness K p n d E j ↔ ∃ s, s ≤ d ∧ s ≤ j ∧ j+s ≤ n ∧
      rank (box K p (n-2*s)) (d-s) (shift E s) <
      rank (box K p (n-2*s)) (d-s) (insert (j-s) (shift E s)) := by
  constructor
  · rintro ⟨s,a,b,c,h⟩
    exact ⟨s,a,b,c,(h.detect (Grid.realized K p (by omega))).rank_lt⟩
  rintro ⟨s,a,b,c,h⟩
  exact lift_pairs p a b c (box_detect (detect_iff.mpr h))

theorem closure_ranks (p : ℕ) [Fact p.Prime] [CharP K p] {x : Finset ι}
    (card : Fintype.card ι = n) :
    x ∈ closure K d {s | s.card ∈ E} ↔
      ∀ s, s ≤ d → s ≤ x.card → x.card+s ≤ n →
        rank (box (ZMod p) p (n-2*s)) (d-s) (shift E s) =
        rank (box (ZMod p) p (n-2*s)) (d-s) (insert (x.card-s) (shift E s)) := by
  rw [closure_iff p,card,witness_iff_ranks]
  constructor
  · intro no s hd hj hn
    exact le_antisymm (Submodule.finrank_mono (rows_mono (Set.subset_insert _ _)))
      (le_of_not_gt (fun h => no ⟨s,hd,hj,hn,h⟩))
  rintro he ⟨s,a,b,c,h⟩
  exact h.ne (he s a b c)

end LayerClosure

end Mettapedia.Combinatorics.WitnessRigidity
