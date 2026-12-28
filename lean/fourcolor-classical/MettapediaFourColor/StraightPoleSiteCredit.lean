import MettapediaFourColor.StraightPoleTwinCredit

/-!
# Signed balance and the cost of a site with a shared flank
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

namespace Balance
open Station
open scoped Classical
variable {n : ℕ}

open Selection EndCount
open Centre (flag)

def mass (G : SimpleGraph W) [G.LocallyFinite] (x : W) : ℤ :=
  if 7 ≤ G.degree x then bill G x + 88 * (6 - (G.degree x : ℤ)) else 0

def part (G : SimpleGraph W) [G.LocallyFinite] (x : W) : ℤ :=
  max (mass G x) 0

omit [Fintype W] in
theorem part_eq (hi : 7 ≤ G.degree x) : part G x = credit G x := by
  simp only [part,mass,hi,↓reduceIte,credit]
  omega

variable (h : Guards R) (noTurn : ¬SoleTurn G) (quiet : QuietWings G)
include geo h quiet

theorem mass_total : 1056 ≤ ∑ v, mass G v := by
  have cmp (v : W) :
      net G v + (if G.degree v = 5 then 88 else 0) ≤
        if 7 ≤ G.degree v then 88 * (G.degree v : ℤ) - 528 + mass G v -
          6 * (inward G v : ℤ) + 6 * (outward G v : ℤ) else 0 := by
    by_cases high : 7 ≤ G.degree v
    · unfold mass bill
      split_ifs <;> omega
    have := low_net geo h (v := v) (by omega)
    have := geo.minimum_degree v
    split_ifs <;> omega
  have t := Finset.sum_le_sum (s := Finset.univ) fun v _ => cmp v
  rw [Finset.sum_add_distrib,net_zero,zero_add,← Finset.sum_filter,← Finset.sum_filter] at t
  change (∑ _v ∈ Fives G, (88 : ℤ)) ≤ ∑ v ∈ LargeFaces G, _ at t
  have dirs : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  have eq : ∑ v ∈ LargeFaces G, mass G v = ∑ v, mass G v :=
    Finset.sum_subset (Finset.subset_univ _) fun v _ out =>
      ite_eq_right (fun hi => out <| Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    nsmul_eq_mul,← Finset.mul_sum,← Nat.cast_sum,conserved quiet,← dirs,eq] at t
  have := h.balance
  omega

include noTurn

theorem site_cap (x : W) : part G x ≤ 116 * flag G x := by
  by_cases high : 7 ≤ G.degree x
  · rw [part_eq high]
    simp only [flag,high,↓reduceIte,mul_one]
    exact_mod_cast credit_cap geo h high noTurn quiet
  simp [part,mass,high,flag]

theorem one_side (large : 7 ≤ G.degree a) (ax : G.Adj a x) (high : 7 ≤ G.degree x)
    (left : G.Adj x y) (ay : G.Adj a y) (big : 7 ≤ G.degree y) :
    credit G x ≤ 87 := by
  have corner : Linked G (LargeFaces G) x := by
    exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,large⟩,ax.symm⟩,
      y,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,big⟩,left⟩,ay⟩
  have many : 2 ≤ largeDegree G x :=
    Finset.one_lt_card_iff.mpr ⟨a,y,
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr ax.symm,large⟩,
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr left,big⟩,ay.ne⟩
  obtain ⟨_,two,three,four,five⟩ := credit_links geo h noTurn quiet
    (Finset.Subset.refl (LargeFaces G)) high
  by_cases e : largeDegree G x = 2
  · exact two e corner
  omega

theorem middle (ax : G.Adj a x) (left : G.Adj x y) (right : G.Adj x z)
    (ay : G.Adj a y) (az : G.Adj a z) (ne : y ≠ z) :
    (7 ≤ G.degree a →
      part G x + 24 * (flag G y + flag G z) ≤ 48 + 68 * flag G x) ∧
    part G x + 49 * (flag G y + flag G z) ≤ 98 + 67 * flag G x := by
  have cap := site_cap geo h noTurn quiet x
  by_cases high : 7 ≤ G.degree x
  case neg =>
    unfold flag at *
    split_ifs <;> omega
  rw [part_eq high]
  rw [part_eq high] at cap
  have l := fun big => one_side geo h noTurn quiet big ax high left ay
  have r := fun big => one_side geo h noTurn quiet big ax high right az
  have both := two_sides geo h noTurn quiet ax high left right ay az ne
  simp only [flag,high,↓reduceIte] at cap ⊢
  split_ifs <;> constructor <;> omega

end Balance

end
end FourColor.Augment.Local.Straight.Surround
