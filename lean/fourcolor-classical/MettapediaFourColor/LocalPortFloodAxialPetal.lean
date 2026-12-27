import MettapediaFourColor.LocalPortFloodPairedDirection

/-!
# The straight path locates the third petal
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel
open EvenWheelBoundaryReading Fin.NatCast
open Crown (ink)
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
variable [Finite W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) {p x y s t v w a b m : W}


omit [Finite W] [H.LocallyFinite] in
theorem Ray.reverse (h : Ray H v s x) : Ray H x s v := by
  refine ⟨h.stem.symm,h.edge.symm,?_,fun t l r => h.one t r l⟩
  rintro (e|e)
  · exact h.far (.inl e.symm)
  exact h.far (.inr e.symm)

include geo in
theorem read_hex (d : H.Dart) (size : H.degree d.fst = 6) :
    HexLink H d.fst d.snd (fun i => petal R d (-i)) := by
  have turn : ∀ i j : Index 1, Near (-i) (-j) ↔ Near i j := by unfold Near; decide +kernel
  refine ⟨rfl, (petal_injective R d geo.cyclic (n := 1) size).comp neg_injective,
    fun i => petal_adjacent R d (-i), ?_, fun i j =>
      ((petal_edge_iff R d geo.cyclic (n := 1) size geo.triangular
      geo.triangle_facial (-i) (-j)).trans (or_congr eq_comm eq_comm)).trans (turn i j)⟩
  intro y f
  obtain ⟨i,u⟩ := WheelNeighborhood.covers R d geo.cyclic (n := 6) size f
  exact ⟨-i, by change petal R d (- -(i : Index 1)) = y; rw [neg_neg]; exact u⟩

omit [Finite W] [H.LocallyFinite] in
theorem Ray.side {z} (h : Ray H s x p) (e : H.Adj x a) (f : H.Adj s a)
    (link : HexLink H x p z) : a = z 2 ∨ a = z 4 := by
  obtain ⟨i,rfl⟩ := link.2.2.2.1 a e
  have near : Near 3 i := (link.2.2.2.2 _ _).mp (by rwa [←h.reverse.opposite link])
  have pair : ∀ i : Index 1, Near 3 i → i = 2 ∨ i = 4 := by unfold Near; decide +kernel
  exact (pair i near).imp (congrArg z) (congrArg z)

end Flood

end
end FourColor.Augment.Local.Port.Height
