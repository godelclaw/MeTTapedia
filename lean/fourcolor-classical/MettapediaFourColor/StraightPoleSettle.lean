import MettapediaFourColor.StraightPoleRefund

/-!
# Who funds the difference between nominal and actual savings?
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

include geo in
theorem no_supplement (ay : G.Adj a y)
    (none : G.degree y = 6 → nearBare G y = ∅) : supplement G a y = 0 := by
  by_cases high : 7 ≤ G.degree a
  case neg => simp [supplement,high]
  have eq : nominal (station G y) = (save G y : ℤ) := by
    rcases (geo.minimum_degree y).eq_or_lt with k|k
    · exact pent_price high ay k.symm
    by_cases six : G.degree y = 6
    · simp [hex_iff.mpr six,nominal,save,spend,required,none six,six]
    have big : 7 ≤ G.degree y := by omega
    rw [at_large big,(top_iff (geo.minimum_degree _)).mpr big]
    rfl
  simp [supplement,eq]

def incoming (G : SimpleGraph W) [G.LocallyFinite] (y : W) :=
  ∑ a ∈ G.neighborFinset y, supplement G a y

def outgoing (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  ∑ y ∈ G.neighborFinset a, supplement G a y

include geo in
theorem refund_low (h : Guards R) (low : G.degree y ≤ 6) : incoming G y ≤ 4 * proceeds G y := by
  by_cases none : G.degree y = 6 → nearBare G y = ∅
  · have eq : incoming G y = 0 :=
      Finset.sum_eq_zero fun _ m => no_supplement geo ((G.mem_neighborFinset _ _).mp m).symm none
    rw [eq]
    have := low_proceeds geo h low
    omega
  have fail := not_imp.mp none
  obtain ⟨b,ask⟩ := Finset.nonempty_iff_ne_empty.mpr fail.2
  rw [proceeds,Finset.mul_sum]
  exact Finset.sum_le_sum fun _ m => refund_edge geo h fail.1 ask ((G.mem_neighborFinset _ _).mp m)

theorem funded (high : 7 ≤ G.degree a) :
    outgoing G a = 5 * posted G a - 5 * (saved G a : ℤ) := by
  simp only [outgoing,supplement,high,↓reduceIte,← Finset.mul_sum,Finset.sum_sub_distrib,
    posted,saved,Nat.cast_sum,mul_sub]

theorem settle (G : SimpleGraph W) [G.LocallyFinite] :
    ∑ y, incoming G y = ∑ a, outgoing G a := by
  have eq (i) : G.neighborFinset i = Finset.univ.filter (G.Adj i) := by ext; simp
  simp only [incoming,outgoing,eq,Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [adj_comm]

end
end FourColor.Augment.Local.Straight.Surround
