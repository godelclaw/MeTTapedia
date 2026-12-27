import MettapediaFourColor.LocalPortDiamondSink

/-!
# A pair of large vertices across an edge between pentagons
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Diamond

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {x y h t : W} {b : Fin 8 → W} {p q : W → Ink}
variable [G.LocallyFinite] {S : W → Prop} {P : (W → Ink) → Prop}
  {r : Fin 6 → W}

/-- The two large vertices have distance exactly two. Each is
adjacent to both endpoints of the same edge between fives. -/
def Wall (G : SimpleGraph W) [G.LocallyFinite] (y : W) :=
  ∃ a b v, a ≠ b ∧ ¬G.Adj a b ∧ 7 ≤ G.degree a ∧ 7 ≤ G.degree b ∧
    G.Adj y a ∧ G.Adj y b ∧ G.Adj y v ∧ G.degree v = 5 ∧ G.Adj v a ∧ G.Adj v b

theorem Guard.wall (geo : WheelGeometricDomain.Data R) (g : Guard R y h t) : Wall G y := by
  obtain ⟨z,row,_,u,c,v⟩ := g
  refine ⟨z 2,z 4,z 3,fun e => ?_,?_,u,v,row.spoke _,row.spoke _,row.spoke _,c,
    (row.edge geo.triangular 2).symm,row.edge geo.triangular 3⟩
  · have := row.dist e
    contradiction
  intro adj
  rcases geo.triangle_facial y (z 2) (z 4) (row.spoke _) adj (row.spoke _).symm with e|e
  · have f : Corner R y (z 2) (z 1) := row.order 1
    have := row.dist (corner_right_unique e f)
    contradiction
  have f : Corner R y (z 3) (z 2) := row.order 2
  have := row.dist (corner_left_unique e f)
  contradiction

/-- Each component of adjacent pentagons can leave across two
hexagons and arrive at another pentagon with a five-neighbour.
It need not reach a different component. -/
def Crossings (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ x, Coupled G x → ∃ c y h t, Along G (Low G) x c ∧
    Seam G (Low G) c y h t ∧ Coupled G y

theorem Sheltered.wall (geo : WheelGeometricDomain.Data R) (g : Sheltered R x)
    (five : Coupled G x) (supply : Crossings G) : ∃ y, Coupled G y ∧ Wall G y := by
  obtain ⟨c,y,h,t,r,w,cy⟩ := supply x five
  exact ⟨y,cy,(g r w cy).wall geo⟩

end Diamond

end
end FourColor.Augment.Local.Port.Dual.Moment
