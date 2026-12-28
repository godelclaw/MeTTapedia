import MettapediaFourColor.StraightPoleCentreBill

/-!
# The last low centre has six large neighbours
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
open Fin.NatCast

theorem six_link : ∀ a b c d : Fin 3,
    let g : Index 2 → ℕ := ![6,7,degreeTag a,degreeTag b,degreeTag c,degreeTag d,7]
    ¬ quadSeven g → 238 ≤ sharpQuote g := by
  decide +kernel

include geo in
theorem high_next {n : ℕ} (d : G.Dart) (num : G.degree d.fst = n + 5)
    (all : ∀ x, G.Adj d.snd x → 7 ≤ G.degree x) :
    7 ≤ G.degree (places R d (1 : Index n)) ∧
    7 ≤ G.degree (places R d (-1 : Index n)) ∧ 2 ≤ largeDegree G d.fst := by
  have zero : places R d (0 : Index n) = d.snd := by
    rw [places,neg_zero]
    change ((R.vertexRotation ^ (0 : ℕ)) d).snd = d.snd
    rw [pow_zero]
    rfl
  have pos := places_adj geo d num 0
  have neg := places_adj geo d num (-1)
  have diff := places_ne geo d num (-1)
  rw [zero,zero_add] at pos
  rw [neg_add_cancel,zero] at neg
  rw [neg_add_cancel,zero_add] at diff
  exact ⟨all _ pos,all _ neg.symm,Finset.one_lt_card_iff.mpr ⟨_,_,
    Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr (petal_adjacent R d _),all _ neg.symm⟩,
    Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr (petal_adjacent R d _),all _ pos⟩,diff⟩⟩

include geo in
theorem around_six (h : Guards R) (noTurn : ¬SoleTurn G) (six : G.degree a = 6)
    (all : ∀ x, G.Adj a x → 7 ≤ G.degree x) (ax : G.Adj a x) :
    238 ≤ valueAt G x := by
  let d : G.Dart := ⟨(x,a),ax.symm⟩
  have high := all x ax
  by_cases seven : G.degree x = 7
  case neg =>
    let n := G.degree x - 5
    have num : G.degree d.fst = n+5 := (Nat.sub_add_cancel (geo.minimum_degree x)).symm
    have pair : 2 ≤ largeDegree G x := (high_next geo d num all).2.2
    have := value_degree geo h high
    omega
  have num : G.degree d.fst = 2+5 := seven
  obtain ⟨l,r,_⟩ := high_next geo d num all
  let f : Index 2 → ℕ := rowTier R d
  let c (i : Index 2) := tag (station G (places R d i))
  have read (i : Index 2) : degreeTag (c i) = f i := tag_tier _
  have mid : f 0 = 6 :=
    (tier_of (geo.minimum_degree (places R d (0 : Index 2)))).2.1.mpr six
  have left : f 1 = 7 := (tier_of (geo.minimum_degree _)).2.2.mpr l
  have right : f 6 = 7 := (tier_of (geo.minimum_degree _)).2.2.mpr r
  have shape : ![6,7,degreeTag (c 2),degreeTag (c 3),degreeTag (c 4),degreeTag (c 5),7] = f := by
    funext i
    fin_cases i <;> first | exact read _ | exact mid.symm | exact left.symm | exact right.symm
  have test := six_link (c 2) (c 3) (c 4) (c 5)
  dsimp only at test
  rw [shape] at test
  refine (test ?_).trans (sharp_quote geo d num h noTurn)
  rintro ⟨j,w⟩
  simp only [f,rowTier,(tier_of (geo.minimum_degree _)).1] at w
  exact h.shut (four_window geo d num j w)


end Centre

end
end FourColor.Augment.Local.Straight.Surround
