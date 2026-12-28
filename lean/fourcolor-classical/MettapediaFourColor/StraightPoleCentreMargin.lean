import MettapediaFourColor.StraightPoleCentreStrict

/-!
# Every large centre retains at least one unit per position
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

namespace Centre
variable {n : ℕ}

theorem shift_margin (cost weight mark : Index n → ℤ)
    (per : ∀ i, 2 * cost (i+1) + 26 * (mark i + mark (i+1+1)) + 2 ≤
      2 * weight (i+1) + 52 * mark (i+1)) :
    (∑ i, cost (i+1)) + (n+5 : ℕ) ≤ ∑ i, weight (i+1) := by
  have shift (f : Index n → ℤ) : ∑ i, f (i+1) = ∑ i, f i :=
    Equiv.sum_comp (Equiv.addRight (1 : Index n)) f
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => per i
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at total
  rw [shift (fun i => mark (i+1)),shift mark,Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ,Fintype.card_fin] at total
  omega

include geo in
theorem margin (h : Guards R) (noTurn : ¬SoleTurn G)
    (clean : ¬Spill G) (large : 7 ≤ G.degree a) :
    neighbourBill G a + G.degree a ≤ valueAt G a := by
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
  let d : G.Dart := ⟨(a,x),e⟩
  let n := G.degree a - 5
  have num : G.degree d.fst = n+5 := (Nat.sub_add_cancel (geo.minimum_degree a)).symm
  refine le_trans (b := ∑ y ∈ G.neighborFinset d.fst, price G y) ?_ ?_
  · change (∑ y ∈ G.neighborFinset d.fst, bill G y) + (G.degree a : ℤ) ≤ _
    rw [around_sum d num geo.cyclic (bill G),around_sum d num geo.cyclic (price G)]
    let pos : Index n → W := places R d
    have meet (i) : G.Adj a (pos i) := petal_adjacent R d _
    have eq : G.degree a = n+5 := num
    rw [eq]
    exact shift_margin (fun i => bill G (pos i)) (fun i => price G (pos i))
      (fun i => flag G (pos i)) fun i =>
        strict_middle geo h noTurn clean large (meet (i+1)) (places_adj geo d num i).symm
          (places_adj geo d num (i+1)) (meet i) (meet (i+1+1)) (places_ne geo d num i)
  rw [price_total]
  exact value_floor geo d num h large


end Centre

end
end FourColor.Augment.Local.Straight.Surround
