import MettapediaFourColor.LocalPortEntryBound

/-!
# Fifteen simultaneous opportunities

After subtracting twelve per high vertex, each high vertex
requires at least 24 units. Euler supplies 24 times their number
less 72. At five units per distinct eligible pentagon, at least
fifteen such pentagons are necessary.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

namespace Budget
open CurvatureSixStarSupply
local instance (W : Type) : DecidableEq W := Classical.typeDecidableEq W

variable {V : Type} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]

def bill (y : V) : ℕ :=
  6 * (other G y - 2) + ∑ x ∈ fives G, if G.Adj y x then rate G y x else 0

theorem sum_rate (y : V) :
    (∑ x ∈ G.neighborFinset y, rate G y x) =
    ∑ x ∈ fives G, if G.Adj y x then rate G y x else 0 := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_subset
  · intro x hx
    exact (G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hx).2
  intro x hx hn
  have ne : G.degree x ≠ 5 := fun d => hn (Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩,(G.mem_neighborFinset _ _).mp hx⟩)
  simp [rate,ne]

theorem bill_eq {y : V} (spare : 2 ≤ other G y) :
    bill G y + 12 = ∑ x ∈ G.neighborFinset y, share G y x := by
  have slots : (∑ x ∈ G.neighborFinset y, if G.degree x = 5 then 0 else 6) =
      other G y * 6 := by
    rw [row,← smul_eq_mul,← Finset.sum_const,Finset.sum_filter]
    simp only [ite_not]
  simp only [share,Finset.sum_add_distrib,slots,bill,sum_rate]
  omega

variable {G} {R : Data G} (geo : WheelGeometricDomain.Data R)

include geo

theorem bill_bound {y : V} (high : 7 ≤ G.degree y) (spare : 2 ≤ other G y) :
    24 ≤ bill G y := by
  have eq := bill_eq G spare
  by_cases low : score G y ≤ 11
  · have := cheap_share geo high low spare
    omega
  have pay : 3 * score G y = ∑ x ∈ G.neighborFinset y, share G y x := by
    rw [← eq, bill,← sum_rate]
    have same : rate G y = fun x => 3 * fee G y x := by
      funext x
      by_cases f : G.degree x = 5 <;> simp [rate,low,f,fee]
    rw [same,← Finset.mul_sum,score]
    omega
  omega

theorem fifteen (euler : (fives G).card = 12 + negativeCurvature G)
    (need : ∀ x ∈ fives G, 1 ≤ contacts G x)
    (reserve : ∀ y ∈ high G, 2 ≤ other G y) :
    15 ≤ (entries G).card := by
  have total : (∑ _y ∈ high G, 24) ≤ ∑ y ∈ high G, bill G y :=
    Finset.sum_le_sum (fun y hy => bill_bound geo (Finset.mem_filter.mp hy).2 (reserve y hy))
  simp only [bill,Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum] at total
  rw [Finset.sum_comm (s := high G) (t := fives G)] at total
  have upper := Finset.sum_le_sum (s := fives G) (fun x hx =>
    rates geo (x := x) (Finset.mem_filter.mp hx).2)
  have filter : (fives G).filter (fun x => x ∈ entries G) = entries G :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter,filter,
    Finset.sum_const,smul_eq_mul] at upper
  have book := account G euler need reserve
  unfold highCount at book
  omega

end Budget
end
end FourColor.Augment.Local.Port.Wheel
