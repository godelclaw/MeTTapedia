import MettapediaFourColor.StraightCoinAccount

/-!
# A common bound and two readings of the rim of a large vertex
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel Parallel Ternary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

namespace Pay
open Station
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {n : ℕ} [Fintype W] (geo : WheelGeometricDomain.Data R) {v : W}

namespace Account
open EndCount

variable (c : Account)

/-- The only comparison between two kinds of pentagons needed at a
large vertex. The second row bounds *either* actual fee whenever the
two flanks permit the pentagon to have just this large neighbour. -/
def estimate (l y r : ℕ) := c.onRim topSite l (leastStation l y r) r

def Reads : Prop :=
  ∀ l y r : Station, (y = soleFive → tier l ≠ 7 ∧ tier r ≠ 7) →
    (y = soleFive → l = sixSite ∨ r = sixSite) →
    c.onRim topSite (tier l) y (tier r) ≤ c.estimate (tier l) (tier y) (tier r)

theorem coin_reads : coin.Reads := by
  intro l y r
  cases l <;> cases y <;> cases r <;> decide +kernel

/-- At seven there is extra geometric information two positions away. -/
def tight (ll l y r rr : ℕ) :=
  if y = 5 ∧ (ll = 5 ∨ rr = 5) then c.onRim topSite l otherFive r
  else c.estimate l y r

def onRow (w : Index n → ℕ) := ∑ i, c.estimate (w i) (w (i+1)) (w (i+1+1))

def atSeven (w : Index 2 → ℕ) :=
  ∑ i, c.tight (w (i-1)) (w i) (w (i+1)) (w (i+1+1)) (w (i+1+1+1))

include geo in
theorem net_high (h : Guards R) (d : G.Dart) (num : G.degree d.fst = n + 5)
    (high : 7 ≤ G.degree d.fst) :
    c.net G d.fst =
      ∑ i : Index n, c.onRim topSite (rowTier R d i) (station G (places R d (i+1)))
        (rowTier R d (i+1+1)) := by
  rw [net_rim geo c d num,(top_iff (geo.minimum_degree _)).mpr high]
  apply Finset.sum_congr rfl
  intro i _
  rw [extra_zero geo c h d (by omega), add_zero,
      show c.extra G d.fst = 0 by simp [extra,BareFive,show G.degree d.fst ≠ 5 by omega],sub_zero]

include geo in
/-- Every large neighbour saves the full allowance for one position. -/
theorem coarse {k : ℤ}
    (cap : ∀ l y r : Station, c.onRim topSite (tier l) y (tier r) ≤
      k - (if tier y = 7 then k else 0))
    (h : Guards R) (high : 7 ≤ G.degree v) :
    c.net G v ≤ k * ((G.degree v : ℤ) - largeDegree G v) := by
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := v)).mp (by omega)
  let d : G.Dart := ⟨(v,x),e⟩
  let j := G.degree v - 5
  have num : G.degree d.fst = j + 5 := (Nat.sub_add_cancel (show 5 ≤ G.degree v by omega)).symm
  change c.net G d.fst ≤ k * ((G.degree d.fst : ℤ) - largeDegree G d.fst)
  rw [net_high geo c h d num high,← read_tops geo d num,mul_sub]
  let w : Index j → ℕ := rowTier R d
  have eq : ∑ i, (if w (i+1) = 7 then k else 0) = k * (tops w : ℤ) := by
    refine (Equiv.sum_comp (Equiv.addRight (1 : Index j))
      (fun i => if w i = 7 then k else 0)).trans ?_
    simp only [tops,Nat.cast_sum,Finset.mul_sum,mul_ite,mul_one,mul_zero,Nat.cast_ite,
      Nat.cast_one,Nat.cast_zero]
  have e1 : ∑ _ : Index j, k = k * (G.degree d.fst : ℤ) := by
    simp [num,Index,mul_comm]
  rw [← eq,← e1,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => cap _ _ _

theorem coin_cap : ∀ l y r : Station, coin.onRim topSite (tier l) y (tier r) ≤
    18 - (if tier y = 7 then 18 else 0) := by
  intro l y r
  cases l <;> cases y <;> cases r <;> decide +kernel

variable (ok : c.Reads)
include ok geo
theorem high_on_rim (h : Guards R) (d : G.Dart) (num : G.degree d.fst = n + 5)
    (high : 7 ≤ G.degree d.fst) (i : Index n) :
    c.onRim topSite (rowTier R d i) (station G (places R d (i+1))) (rowTier R d (i+1+1)) ≤
      c.estimate (rowTier R d i) (rowTier R d (i+1)) (rowTier R d (i+1+1)) := by
  refine ok _ _ _ ?_ (private_flanks geo d num h high i)
  intro one
  have single := (sole_iff.mp one).2.2
  have low {x} (ax : G.Adj d.fst x) (e : G.Adj (places R d (i+1)) x) :
      tier (station G x) ≠ 7 :=
    fun u => single ⟨_,_,ax.ne,(petal_adjacent R d _).symm,high,e,
      (tier_of (geo.minimum_degree _)).2.2.mp u⟩
  exact ⟨low (petal_adjacent R d _) (places_adj geo d num i).symm,
    low (petal_adjacent R d _) (places_adj geo d num (i+1))⟩

theorem upper (h : Guards R) (d : G.Dart) (num : G.degree d.fst = n + 5)
    (high : 7 ≤ G.degree d.fst) : c.net G d.fst ≤ c.onRow (n := n) (rowTier R d) := by
  rw [net_high geo c h d num high]
  exact Finset.sum_le_sum fun i _ => high_on_rim geo c ok h d num high i

theorem seven (h : Guards R) (noTurn : ¬SoleTurn G)
    (d : G.Dart) (deg : G.degree d.fst = 2 + 5) : c.net G d.fst ≤ c.atSeven (rowTier R d) := by
  have high : 7 ≤ G.degree d.fst := deg.ge
  rw [net_high geo c h d deg high]
  apply Finset.sum_le_sum
  intro i _
  unfold tight
  split
  next hit =>
    simp only [rowTier,(tier_of (geo.minimum_degree _)).1] at hit
    have j := not_private geo noTurn d deg i hit.1 hit.2
    have touch : Touch G (places R d (i+1)) := ⟨_,(petal_adjacent R d _).symm,high⟩
    rw [show station G (places R d (i+1)) = otherFive by simp [station,hit.1,touch,j]]
  exact high_on_rim geo c ok h d deg high i

end Account

open EndCount

/-- A request extending a pair may not land on a six. -/
abbrev lands (w : Index 2 → ℕ) :=
  ∃ i, w (i+1) = 6 ∧ leaving (fun j => decide (w j = 5)) i = 1

omit [Fintype W] in
include geo in
theorem cannot_land [Finite W] (quiet : QuietWings G) (d : G.Dart)
    (deg : G.degree d.fst = 7) : ¬ lands (rowTier R d) := by
  let := Fintype.ofFinite W
  rintro ⟨i,low,req⟩
  have bits : (fun i : Index 2 => decide (rowTier R d i = 5)) =
      (fun i : Index 2 => decide (G.degree (places R d i) = 5)) := by
    funext j
    simp only [rowTier,(tier_of (geo.minimum_degree _)).1]
  rw [bits] at req
  have t := departures_ge geo d deg i
  rw [req] at t
  unfold EndCount.transfer at t
  split at t
  next push =>
    have sm : G.degree (places R d (i+1)) = 6 := (tier_of (geo.minimum_degree _)).2.1.mp low
    exact (by decide : ¬ 7 ≤ 6) ((quiet.higher push).trans_eq sm)
  omega

end Pay
end
end FourColor.Augment.Local.Straight.Surround
