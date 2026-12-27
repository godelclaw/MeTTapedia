import MettapediaFourColor.LocalPortFloodPlainGain

/-!
# Opposite petals are the only remaining way to meet an isolated pentagon
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Wheel
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable
  [Finite W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) (d : H.Dart)
  (deg : H.degree d.fst = 6)
  (sep : ∀ i, H.Adj d.snd i → H.degree i ≠ 5)
  (unique : ¬Paired H d.snd)
local notation "ray" => fun i : Index 1 => petal R d (-i)

include geo deg sep unique in
theorem separated_opposite {i : Index 1} (five : H.degree (ray i) = 5) : i = 0 ∨ i = 3 := by
  by_cases z : i = 0
  · exact .inl z
  have far : ray i ≠ d.snd := by
    intro e
    have v : -i = 0 := petal_injective R d geo.cyclic (n := 1) deg e
    exact z (neg_eq_zero.mp v)
  have miss : ¬ H.Adj d.snd (ray i) := fun e => sep _ e five
  have adj {j k : Index 1} (next : j = k + 1 ∨ k = j + 1) :
      H.Adj (ray j) (ray k) := by
    have s : ∀ a b : Index 1, (a = b + 1 ∨ b = a + 1) →
        -b = -a + 1 ∨ -a = -b + 1 := by decide +kernel
    exact (petal_edge_iff R d geo.cyclic deg geo.triangular geo.triangle_facial _ _).mpr
      (s j k next)
  have cases : ∀ a : Index 1, a = 0 ∨ a = 3 ∨ (0 = a+1 ∨ a = 0+1) ∨
      ∃ j, (0 = j+1 ∨ j = 0+1) ∧ (j = a+1 ∨ a = j+1) := by decide +kernel
  rcases cases i with e|e|e|⟨j,f,k⟩
  · exact .inl e
  · exact .inr e
  · exact (miss (adj e)).elim
  have l := petal_adjacent R d (-i)
  have t := petal_adjacent R d (-j)
  exact (unique ⟨_,⟨five,miss,far,_,d.adj.symm,l⟩,_,_,d.adj.symm,l,adj f,adj k,t.ne⟩).elim

include geo deg in
theorem only_opposite (iso : Isolated H d.snd) (away : ¬Paired H d.snd)
    {i : Index 1} (five : H.degree (ray i) = 5) : i = 0 ∨ i = 3 :=
  separated_opposite geo d deg (fun _ e => by rw [iso.2 _ e]; decide) away (i := i) five

end Flood

end
end FourColor.Augment.Local.Port.Height
