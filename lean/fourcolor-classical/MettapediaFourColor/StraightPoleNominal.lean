import MettapediaFourColor.StraightPoleSecondTransfer

/-!
# Why the second transfer applies on actual large rims
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

open Station
variable {n : ℕ}

omit [Fintype W] in
theorem hex_iff : station G y = sixSite ↔ G.degree y = 6 := by
  unfold station
  split_ifs <;> simp_all

include geo in
theorem sole_flank (guard : Protected G) (high : 7 ≤ G.degree a)
    (ap : G.Adj a p) (ay : G.Adj a y) (aq : G.Adj a q) (ne : p ≠ q)
    (yp : G.Adj y p) (yq : G.Adj y q) (one : station G y = soleFive) :
    station G p = sixSite ∨ station G q = sixSite := by
  obtain ⟨dy,_,single⟩ := sole_iff.mp one
  have sm (v) (e : G.Adj a v) (u : G.Adj y v) : G.degree v = 5 ∨ G.degree v = 6 := by
    have low : ¬7 ≤ G.degree v := fun h => single ⟨a,v,e.ne,ay.symm,high,u,h⟩
    have := geo.minimum_degree v
    omega
  by_contra! h
  exact single (guard high ap ay aq yp yq ne
    ((sm _ ap yp).resolve_right (mt hex_iff.mpr h.1)) (by omega)
    ((sm _ aq yq).resolve_right (mt hex_iff.mpr h.2)))

def rimStations (R : Data G) (d : G.Dart) (i : Index n) := station G (places R d i)

variable (d : G.Dart) (deg : G.degree d.fst = n + 5)
include geo deg

theorem private_flanks (h : Guards R) (high : 7 ≤ G.degree d.fst) :
    AdjacentHex (n := n) (rimStations R d) := by
  intro i
  exact sole_flank geo h.guard high (petal_adjacent R d _) (petal_adjacent R d _)
    (petal_adjacent R d _) (places_ne geo d deg i)
    (places_adj geo d deg i).symm (places_adj geo d deg (i+1))

theorem nominal_exact (h : Guards R) (high : 7 ≤ G.degree d.fst) (eq : saved G d.fst = 40) :
    (∑ i : Index n, nominal (rimStations R d (i+1))) = 40 := by
  have read (x) (ax : G.Adj d.fst x) : nominal (station G x) = (save G x : ℤ) := by
    rcases (geo.minimum_degree x).eq_or_lt with k|k
    · have t : Touch G x := ⟨_,ax.symm,high⟩
      rw [at_five k.symm t]
      by_cases sh : JointAt G x <;> simp [station,k.symm,t,sh,nominal]
    have w := not_five_cost h k
    have m := exact_at geo h high eq ax
    have b : save G x ≤ 10 := Nat.sub_le _ _
    have ten : save G x = 10 := by omega
    rw [ten]
    unfold station
    split_ifs <;> first | rfl | omega
  have turn := around_sum d deg geo.cyclic (fun x => nominal (station G x))
  rw [← show _ = ∑ i : Index n, nominal (rimStations R d (i+1)) from turn]
  calc
    _ = ∑ v ∈ G.neighborFinset d.fst, (save G v : ℤ) :=
      Finset.sum_congr rfl fun v m => read v ((G.mem_neighborFinset _ _).mp m)
    _ = 40 := by rw [← Nat.cast_sum,← saved,eq]; rfl

theorem weights :
    (∑ i : Index n, weight (rimStations R d (i+1))) =
      10 * (G.degree d.fst + (largeDegree G d.fst : ℤ)) := by
  let c (x) : ℤ := if 7 ≤ G.degree x then 1 else 0
  have eq : ∑ v ∈ G.neighborFinset d.fst, c v = (largeDegree G d.fst : ℤ) := by
    unfold c largeDegree
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [← eq,around_sum d deg geo.cyclic]
  calc
    _ = ∑ i : Index n, (10 + 10 * c (places R d (i+1))) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [weight,rimStations,(tier_of (geo.minimum_degree _)).2.2,c]
      split <;> decide
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,deg]
      ring

end
end FourColor.Augment.Local.Straight.Surround
