import MettapediaFourColor.LocalPortWingsChart

/-!
# Recover every incident dart from the local rotation
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
namespace Wings
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}

variable [Finite W] {z : Label → W} (geo : WheelGeometricDomain.Data R)
    (h : Chart R z) {c : Cell} {a b : W}
include geo h

theorem Chart.injective_row (c : Cell) : Function.Injective (fun i => z (tip c i)) := by
  classical
  let := Fintype.ofFinite W
  apply ExceptionalCoreLocalInjectivity.corner_chain_injective R geo.cyclic (z (base c))
    (pos c) _ (fun i => (h.turn c i).1) _ (h.size c).ge
  intro i l
  have eq : succ c ⟨i,by omega⟩ = ⟨i+1,l⟩ := Fin.ext (Nat.mod_eq_of_lt l)
  rw [← eq]
  exact h.turn _ _

theorem Chart.cover (a₀ : G.Adj (z (base c)) a) : ∃ i, z (tip c i) = a := by
  let f : Fin (count c) → G.neighborSet (z (base c)) :=
    fun i => ⟨_,(h.turn c i).1⟩
  have bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ eq => h.injective_row geo c (congrArg Subtype.val eq),
      by rw [Fintype.card_fin,card_neighborSet_eq_degree,h.size]⟩
  obtain ⟨i,e⟩ := bij.2 ⟨a,a₀⟩
  exact ⟨i,congrArg Subtype.val e⟩

theorem Chart.read (corner : Corner R (z (base c)) a b) :
    ∃ i, z (tip c i) = a ∧ z (tip c (succ c i)) = b := by
  obtain ⟨i,rfl⟩ := h.cover geo corner.1
  exact ⟨i,rfl,distinct_next R (h.turn c i) corner⟩

variable {i j : Label}

theorem Chart.different (p : AtCell c i) (q : AtCell c j) (ne : i ≠ j) : z i ≠ z j := by
  obtain ⟨k,rfl⟩ := p
  obtain ⟨l,rfl⟩ := q
  exact fun eq => ne (congrArg (tip c) (h.injective_row geo c eq))

theorem Chart.lift (p : AtCell c i) (q : AtCell c j)
    (t : Corner R (z (base c)) (z i) (z j)) : Step c i j := by
  obtain ⟨l,e,f⟩ := h.read geo t
  exact ⟨l,Classical.byContradiction fun ne => h.different geo ⟨l,rfl⟩ p ne e,
    Classical.byContradiction fun ne => h.different geo ⟨_,rfl⟩ q ne f⟩

end Wings
end
end FourColor.Augment.Local.Port.Wheel.Parallel
