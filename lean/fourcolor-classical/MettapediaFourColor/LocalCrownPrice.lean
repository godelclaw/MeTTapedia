import Mathlib.Tactic.LinearCombination
import MettapediaFourColor.LocalCrown

/-!
# Certifying the best cut by twelve odd faces

Each pentagon must contain at least one monochromatic edge. Pair the
faces in order of leaf removal in their adjacency graph. Give the
two faces of pair i weights 13-i and i. Their total is 78. Every
edge receives at most 12 except the six paired edges, which receive
13. Thus equality at six monochromatic edges forces all six pairs.
-/
namespace FourColor.Augment.Local.Crown
open SimpleGraph Mettapedia.GraphTheory.FourColor
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

private def miss (a b : F2) : ℕ := if a = b then 1 else 0
private theorem pent : ∀ a b c d e, 1 ≤ miss a b + miss b c + miss c d + miss d e +
    miss e a := by decide +kernel

private def six : List (X × X) :=
  [(2,7),(3,9),(11,19),(22,29),(25,26),(36,37)]

set_option maxHeartbeats 3000000 in
-- A linear combination of twelve inequalities on the 47 edges.
private theorem charges (f : X × X → ℕ)
    (p7 : 1 ≤ f (5, 12) + f (5, 11) + f (11, 19) + f (19, 20) + f (12, 20))
    (p11 : 1 ≤ f (11, 18) + f (18, 26) + f (26, 27) + f (19, 27) + f (11, 19))
    (p10 : 1 ≤ f (10, 18) + f (10, 17) + f (17, 25) + f (25, 26) + f (18, 26))
    (p18 : 1 ≤ f (25, 26) + f (25, 32) + f (32, 33) + f (27, 33) + f (26, 27))
    (p20 : 1 ≤ f (32, 36) + f (36, 37) + f (34, 37) + f (33, 34) + f (32, 33))
    (p19 : 1 ≤ f (30, 31) + f (30, 35) + f (35, 37) + f (36, 37) + f (31, 36))
    (p17 : 1 ≤ f (22, 23) + f (22, 29) + f (29, 35) + f (30, 35) + f (23, 30))
    (p12 : 1 ≤ f (13, 14) + f (13, 21) + f (21, 29) + f (22, 29) + f (14, 22))
    (p4 : 1 ≤ f (2, 6) + f (6, 13) + f (13, 14) + f (7, 14) + f (2, 7))
    (p2 : 1 ≤ f (0, 2) + f (2, 7) + f (7, 8) + f (3, 8) + f (0, 3))
    (p1 : 1 ≤ f (0, 1) + f (0, 3) + f (3, 9) + f (4, 9) + f (1, 4))
    (p5 : 1 ≤ f (3, 9) + f (3, 8) + f (8, 15) + f (15, 16) + f (9, 16))
    : 78 ≤ 12 * (rim.map f).sum + (six.map f).sum := by
  simp only [rim,six,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  have waste := Nat.zero_le (5 * f (0, 1) + 7 * f (0, 2) + 5 * f (1, 4) + 4 * f (2, 6) +
    1 * f (3, 8) + 5 * f (4, 9) + 4 * f (6, 13) + 7 * f (7, 8) +
    4 * f (7, 14) + 6 * f (8, 15) + 6 * f (9, 16) + 1 * f (10, 17) +
    1 * f (10, 18) + 11 * f (11, 18) + 8 * f (13, 21) + 8 * f (14, 22) +
    6 * f (15, 16) + 1 * f (17, 25) + 11 * f (19, 27) + 8 * f (21, 29) +
    3 * f (22, 23) + 3 * f (23, 30) + 10 * f (25, 32) + 9 * f (26, 27) +
    10 * f (27, 33) + 3 * f (29, 35) + 9 * f (30, 31) + 9 * f (31, 36) +
    2 * f (32, 36) + 2 * f (33, 34) + 2 * f (34, 37) + 9 * f (35, 37))
  linear_combination 12 * p7 + 1 * p11 + 11 * p10 + 2 * p18 + 10 * p20 + 3 * p19 +
    9 * p17 + 4 * p12 + 8 * p4 + 5 * p2 + 7 * p1 + 6 * p5 + waste

def hits (r : Finset (X × X)) (q : X → F2) :=
  r.filter fun e => q e.1 = q e.2

private theorem score (q : X → F2) :
    78 ≤ 12 * (hits rim.toFinset q).card + (hits forcedPairs q).card := by
  have b : forcedPairs = six.toFinset := by decide +kernel
  rw [b,hits,hits,Finset.card_filter,Finset.card_filter,List.sum_toFinset _
    (show rim.Nodup by decide +kernel),List.sum_toFinset _ (show six.Nodup by decide +kernel)]
  apply charges (fun e => miss (q e.1) (q e.2))
  · have h := pent (q 12) (q 5) (q 11) (q 19) (q 20)
    simpa only [miss,
      eq_comm (a := q 12) (b := q 5),
      eq_comm (a := q 20) (b := q 12)] using h
  · have h := pent (q 11) (q 18) (q 26) (q 27) (q 19)
    simpa only [miss,
      eq_comm (a := q 27) (b := q 19),
      eq_comm (a := q 19) (b := q 11)] using h
  · have h := pent (q 18) (q 10) (q 17) (q 25) (q 26)
    simpa only [miss,
      eq_comm (a := q 18) (b := q 10),
      eq_comm (a := q 26) (b := q 18)] using h
  · have h := pent (q 26) (q 25) (q 32) (q 33) (q 27)
    simpa only [miss,
      eq_comm (a := q 26) (b := q 25),
      eq_comm (a := q 33) (b := q 27),
      eq_comm (a := q 27) (b := q 26)] using h
  · have h := pent (q 32) (q 36) (q 37) (q 34) (q 33)
    simpa only [miss,
      eq_comm (a := q 37) (b := q 34),
      eq_comm (a := q 34) (b := q 33),
      eq_comm (a := q 33) (b := q 32)] using h
  · have h := pent (q 31) (q 30) (q 35) (q 37) (q 36)
    simpa only [miss,
      eq_comm (a := q 31) (b := q 30),
      eq_comm (a := q 37) (b := q 36),
      eq_comm (a := q 36) (b := q 31)] using h
  · have h := pent (q 23) (q 22) (q 29) (q 35) (q 30)
    simpa only [miss,
      eq_comm (a := q 23) (b := q 22),
      eq_comm (a := q 35) (b := q 30),
      eq_comm (a := q 30) (b := q 23)] using h
  · have h := pent (q 14) (q 13) (q 21) (q 29) (q 22)
    simpa only [miss,
      eq_comm (a := q 14) (b := q 13),
      eq_comm (a := q 29) (b := q 22),
      eq_comm (a := q 22) (b := q 14)] using h
  · have h := pent (q 2) (q 6) (q 13) (q 14) (q 7)
    simpa only [miss,
      eq_comm (a := q 14) (b := q 7),
      eq_comm (a := q 7) (b := q 2)] using h
  · have h := pent (q 0) (q 2) (q 7) (q 8) (q 3)
    simpa only [miss,
      eq_comm (a := q 8) (b := q 3),
      eq_comm (a := q 3) (b := q 0)] using h
  · have h := pent (q 1) (q 0) (q 3) (q 9) (q 4)
    simpa only [miss,
      eq_comm (a := q 1) (b := q 0),
      eq_comm (a := q 9) (b := q 4),
      eq_comm (a := q 4) (b := q 1)] using h
  · have h := pent (q 9) (q 3) (q 8) (q 15) (q 16)
    simpa only [miss,
      eq_comm (a := q 9) (b := q 3),
      eq_comm (a := q 16) (b := q 9)] using h

theorem price (q : X → F2) :
    6 ≤ (hits rim.toFinset q).card ∧
    ((hits rim.toFinset q).card ≤ 6 → ∀ e ∈ forcedPairs, q e.1 = q e.2) := by
  have s := score q
  have t : forcedPairs.card = 6 := by decide +kernel
  have u : (hits forcedPairs q).card ≤ 6 := (Finset.card_filter_le _ _).trans_eq t
  refine ⟨by omega,fun h => Finset.card_filter_eq_iff.mp ?_⟩
  change (hits forcedPairs q).card = _
  omega

end FourColor.Augment.Local.Crown
