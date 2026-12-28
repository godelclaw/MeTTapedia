import MettapediaFourColor.StraightPoleCentreWide

/-!
# A paired transfer at low centres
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
variable (h : Guards R) (noTurn : ¬SoleTurn G)
include geo h noTurn

theorem low_middle (ax : G.Adj a x)
    (left : G.Adj x y) (right : G.Adj x z) (ay : G.Adj a y) (az : G.Adj a z)
    (ne : y ≠ z) :
    (G.degree a = 5 → bill G x + 15 * (flag G y + flag G z) ≤ 30 + 60 * flag G x) ∧
    (G.degree a = 6 → bill G x + 25 * (flag G y + flag G z) ≤ 50 + 49 * flag G x) := by
  by_cases high : 7 ≤ G.degree x
  case neg =>
    simp only [flag,bill,high,↓reduceIte]
    split_ifs <;> omega
  have cap := any_price geo h noTurn x
  have next := fun six => six_neighbour geo h noTurn ax six high
  have pair := wide_price geo h noTurn ax high left right ay az ne
  simp only [flag,high,↓reduceIte]
  split_ifs <;> constructor <;> intro size <;>
    omega

omit h noTurn in
theorem rim_total_for (amount : W → ℤ) (u v w : ℤ)
    (per : ∀ x y z, G.Adj a x → G.Adj x y → G.Adj x z → G.Adj a y → G.Adj a z → y ≠ z →
      amount x + u * (flag G y + flag G z) ≤ v + w * flag G x) :
    (∑ y ∈ G.neighborFinset a, amount y) + (2*u-w) * largeDegree G a ≤ v * G.degree a := by
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp
    (lt_of_lt_of_le (by decide : 0 < 5) (geo.minimum_degree a))
  let d : G.Dart := ⟨(a,x),e⟩
  let n := G.degree a - 5
  have num : G.degree d.fst = n+5 := (Nat.sub_add_cancel (geo.minimum_degree a)).symm
  let pos : Index n → W := places R d
  have meet (i) : G.Adj a (pos i) := petal_adjacent R d _
  have each (i : Index n) (_m : i ∈ Finset.univ) :=
    per (pos (i+1)) (pos i) (pos (i+1+1)) (meet (i+1)) (places_adj geo d num i).symm
      (places_adj geo d num (i+1)) (meet i) (meet (i+1+1)) (places_ne geo d num i)
  have shift (f : Index n → ℤ) : ∑ i, f (i+1) = ∑ i, f i :=
    Equiv.sum_comp (Equiv.addRight (1 : Index n)) f
  have total := Finset.sum_le_sum each
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at total
  rw [shift (fun i => flag G (pos (i+1))),← shift (fun i => flag G (pos i))] at total
  have marks : ∑ i, flag G (pos (i+1)) = (largeDegree G a : ℤ) := by
    rw [show (∑ i, flag G (pos (i+1))) = _ from (around_sum d num geo.cyclic (flag G)).symm]
    change (∑ y ∈ G.neighborFinset a, flag G y) = _
    simp [flag,largeDegree]
  rw [marks,Finset.sum_const,nsmul_eq_mul] at total
  have card : Finset.univ.card (α := Index n) = G.degree a := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact num.symm
  rw [card] at total
  change (∑ y ∈ G.neighborFinset d.fst, amount y) + _ ≤ _
  rw [around_sum d num geo.cyclic]
  unfold pos at total
  linarith

omit h noTurn in
theorem rim_total (u v w : ℤ)
    (per : ∀ x y z, G.Adj a x → G.Adj x y → G.Adj x z → G.Adj a y → G.Adj a z → y ≠ z →
      bill G x + u * (flag G y + flag G z) ≤ v + w * flag G x) :
    neighbourBill G a + (2*u-w) * largeDegree G a ≤ v * G.degree a := by
  exact rim_total_for geo (bill G) u v w per

end Centre

end
end FourColor.Augment.Local.Straight.Surround
