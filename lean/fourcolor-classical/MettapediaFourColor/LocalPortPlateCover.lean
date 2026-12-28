import MettapediaFourColor.LocalPortPlate

/-!
# Recover every incident dart from a patch chart
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
namespace Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
variable {P : Plate}

variable [Finite W] {z : P.Label → W} (geo : WheelGeometricDomain.Data R)
    (h : Chart P R z) {c : P.Cell} {a b : W}
include geo h

theorem Chart.injective_row (c : P.Cell) : Function.Injective (fun i => z (P.tip c i)) := by
  classical
  let := Fintype.ofFinite W
  apply ExceptionalCoreLocalInjectivity.corner_chain_injective R geo.cyclic (z (P.base c))
    (P.positive c) _ (fun i => (h.turn c i).1) _ (h.size c).ge
  intro i l
  have eq : P.succ c ⟨i,by omega⟩ = ⟨i+1,l⟩ := Fin.ext (Nat.mod_eq_of_lt l)
  rw [← eq]
  exact h.turn _ _

theorem Chart.cover (a₀ : G.Adj (z (P.base c)) a) : ∃ i, z (P.tip c i) = a := by
  let f : Fin (P.count c) → G.neighborSet (z (P.base c)) :=
    fun i => ⟨_,(h.turn c i).1⟩
  have bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ eq => h.injective_row geo c (congrArg Subtype.val eq),
      by rw [Fintype.card_fin,card_neighborSet_eq_degree,h.size]⟩
  obtain ⟨i,e⟩ := bij.2 ⟨a,a₀⟩
  exact ⟨i,congrArg Subtype.val e⟩

theorem Chart.read (corner : Corner R (z (P.base c)) a b) :
    ∃ i, z (P.tip c i) = a ∧ z (P.tip c (P.succ c i)) = b := by
  obtain ⟨i,rfl⟩ := h.cover geo corner.1
  exact ⟨i,rfl,distinct_next R (h.turn c i) corner⟩

variable {i j : P.Label}

theorem Chart.different (p : P.AtCell c i) (q : P.AtCell c j) (ne : i ≠ j) : z i ≠ z j := by
  obtain ⟨k,rfl⟩ := p
  obtain ⟨l,rfl⟩ := q
  exact fun eq => ne (congrArg (P.tip c) (h.injective_row geo c eq))

theorem Chart.lift (p : P.AtCell c i) (q : P.AtCell c j)
    (t : Corner R (z (P.base c)) (z i) (z j)) : P.Step c i j := by
  obtain ⟨l,e,f⟩ := h.read geo t
  exact ⟨l,Classical.byContradiction fun ne => h.different geo ⟨l,rfl⟩ p ne e,
    Classical.byContradiction fun ne => h.different geo ⟨_,rfl⟩ q ne f⟩

end Plate
end
end FourColor.Augment.Local.Port.Wheel.Parallel
