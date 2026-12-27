import MettapediaFourColor.LocalPortMomentRim

/-!
# The two triangles flanking an edge of the route
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation
open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {G : SimpleGraph V} {n : ℕ}

open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Dual.Moment Fin.NatCast

def Flank (G : SimpleGraph V) (x y u : V) := G.Adj x u ∧ G.Adj y u

structure Pair (G : SimpleGraph V) (x y l r : V) : Prop where
  left : Flank G x y l
  right : Flank G x y r
  ne : l ≠ r
  gap : ¬G.Adj l r
  all : ∀ u, Flank G x y u → u = l ∨ u = r

variable [Finite V] [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {x y : V}

omit [Finite V] in
include geo in
theorem rim_adj {k : ℕ} [NeZero k] {z : Fin k → V}
    (rim : RimAt R x z) (i j : Fin k) :
    G.Adj (z i) (z j) ↔ i + 1 = j ∨ j + 1 = i := by
  constructor
  · intro a
    rcases geo.triangle_facial _ _ _ (rim.spoke i) a (rim.spoke j).symm with h|h
    · obtain ⟨l,u,v⟩ := rim.account h
      exact .inr ((congrArg (· + 1) (rim.dist u).symm).trans (rim.dist v))
    obtain ⟨l,u,v⟩ := rim.account h
    exact .inl ((congrArg (· + 1) (rim.dist u).symm).trans (rim.dist v))
  rintro (rfl|rfl)
  · exact rim.edge geo.triangular _
  exact (rim.edge geo.triangular _).symm

include geo in
theorem twins (deg : G.degree x = 5 ∨ G.degree x = 6) (edge : G.Adj x y) :
    ∃ l r, Pair G x y l r := by
  rcases deg with h|h
  · obtain ⟨z,rim,rfl⟩ := RimAt.around geo h edge
    refine ⟨z 1,z 4,⟨rim.spoke _,(rim_adj geo rim 0 1).mpr (by decide)⟩,
      ⟨rim.spoke _,(rim_adj geo rim 0 4).mpr (by decide)⟩,rim.dist.ne (by decide),
      (rim_adj geo rim 1 4).not.mpr (by decide),?_⟩
    rintro u ⟨a,b⟩
    obtain ⟨j,rfl⟩ := rim.covers a
    have d := (rim_adj geo rim 0 j).mp b
    exact ((show ∀ i : Fin 5, 0 + 1 = i ∨ i + 1 = 0 → i = 1 ∨ i = 4 by decide)
      j d).imp (congrArg z) (congrArg z)
  obtain ⟨z,rim,rfl⟩ := RimAt.around geo h edge
  refine ⟨z 1,z 5,⟨rim.spoke _,(rim_adj geo rim 0 1).mpr (by decide)⟩,
    ⟨rim.spoke _,(rim_adj geo rim 0 5).mpr (by decide)⟩,rim.dist.ne (by decide),
    (rim_adj geo rim 1 5).not.mpr (by decide),?_⟩
  rintro u ⟨a,b⟩
  obtain ⟨j,rfl⟩ := rim.covers a
  exact ((show ∀ i : Fin 6, 0 + 1 = i ∨ i + 1 = 0 → i = 1 ∨ i = 5 by decide)
    j ((rim_adj geo rim 0 j).mp b)).imp (congrArg z) (congrArg z)

end
end FourColor.Augment.Local.Straight
