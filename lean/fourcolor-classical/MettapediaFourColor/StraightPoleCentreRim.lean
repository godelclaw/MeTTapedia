import MettapediaFourColor.StraightPoleCentreTransfer

/-!
# Pay the whole rim without a bound on its length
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
open scoped Classical
variable {n : ℕ}

omit [Fintype W] in
theorem cyclic (cost weight mark : Index n → ℤ)
    (per : ∀ i, 2 * cost (i+1) + 25 * (mark i + mark (i+1+1)) ≤
      2 * weight (i+1) + 50 * mark (i+1)) :
    ∑ i, cost (i+1) ≤ ∑ i, weight (i+1) := by
  have shift (f : Index n → ℤ) : ∑ i, f (i+1) = ∑ i, f i :=
    Equiv.sum_comp (Equiv.addRight (1 : Index n)) f
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => per i
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at total
  rw [shift (fun i => mark (i+1)),shift mark] at total
  omega

omit [Fintype W] in
theorem price_total (a : W) :
    ∑ x ∈ G.neighborFinset a, price G x =
      20 * (G.degree a + (largeDegree G a : ℤ)) + posted G a := by
  unfold price flag largeDegree posted
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    ← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one,card_neighborFinset_eq_degree]

include geo in
theorem pay (h : Guards R) (noTurn : ¬SoleTurn G) (large : 7 ≤ G.degree a) :
    ∑ x ∈ G.neighborFinset a, bill G x ≤ valueAt G a := by
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
  let d : G.Dart := ⟨(a,x),e⟩
  let n := G.degree a - 5
  have num : G.degree d.fst = n+5 := (Nat.sub_add_cancel (geo.minimum_degree a)).symm
  refine le_trans (b := ∑ y ∈ G.neighborFinset d.fst, price G y) ?_ ?_
  · change ∑ y ∈ G.neighborFinset d.fst, bill G y ≤ _
    rw [around_sum d num geo.cyclic (bill G),around_sum d num geo.cyclic (price G)]
    let pos : Index n → W := places R d
    have meet (i) : G.Adj a (pos i) := petal_adjacent R d _
    exact cyclic (fun i => bill G (pos i)) (fun i => price G (pos i))
      (fun i => flag G (pos i)) fun i =>
        at_middle geo h noTurn large (meet (i+1)) (places_adj geo d num i).symm
          (places_adj geo d num (i+1)) (meet i) (meet (i+1+1)) (places_ne geo d num i)
  rw [price_total]
  exact value_floor geo d num h large


end Centre

end
end FourColor.Augment.Local.Straight.Surround
