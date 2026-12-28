import MettapediaFourColor.StraightPoleRichEnd

/-!
# A single free position among the four private neighbours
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

open Fin.NatCast
include geo

theorem private_index (d : G.Dart) (hub : G.degree d.fst = 2+5)
    (low : ∀ y, G.Adj d.fst y → y ≠ places R d (1 : Index 2) → G.degree y ≤ 6)
    (rich : RichEnd G d.fst (places R d (1 : Index 2))) :
    ∃ j : Index 2, ∀ i : Index 2, 3 ≤ i.val →
      G.degree (places R d i) = if i = j then 6 else 5 := by
  let z : Index 2 → W := places R d
  have adj (i : Index 2) : G.Adj d.fst (z i) := petal_adjacent R d _
  have inj : Function.Injective z := fun _ _ e =>
    neg_injective (petal_injective R d geo.cyclic hub e)
  have ne (i : Index 2) (hi : 3 ≤ i.val) : z i ≠ z 1 :=
    fun e => (show i ≠ 1 by rintro rfl; contradiction) (inj e)
  by_cases miss : ∃ j : Index 2, 3 ≤ j.val ∧ G.degree (z j) ≠ 5
  · obtain ⟨j,hj,bad⟩ := miss
    obtain ⟨x,h⟩ := rich
    have force (i : Index 2) (hi : 3 ≤ i.val) (out : z i ≠ x) : G.degree (z i) = 5 := by
      refine h _ (adj i) (ne i hi) ?_ out
      change ¬G.Adj (petal R d (-(1 : Index 2))) (petal R d (-i))
      rw [petal_edge_iff R d geo.cyclic hub geo.triangular geo.triangle_facial]
      fin_cases i <;> first | contradiction | decide
    have eq : z j = x := Classical.byContradiction fun neq => bad (force j hj neq)
    refine ⟨j,fun i hi => ?_⟩
    split
    · subst i
      have l := geo.minimum_degree (z j)
      have u := low _ (adj j) (ne j hj)
      change G.degree (z j) = 6
      omega
    · exact force i hi fun f => by rename_i n; exact n (inj (f.trans eq.symm))
  refine ⟨0,fun i hi => ?_⟩
  rw [ite_eq_right (show i ≠ 0 by rintro rfl; contradiction)]
  exact Classical.byContradiction fun no => miss ⟨i,hi,no⟩

end
end FourColor.Augment.Local.Straight.Surround
