import MettapediaFourColor.LocalPortFloodSeamClear

/-!
# Ignore isolated deletions when tracing the edge of a hole
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable {S : Set W} {U Y : Finset W} {a b d v : W}

variable [Fintype W]

/-- Retain all live vertices and put back each deletion with no deleted neighbour.
This is a set for the boundary argument only. No recolouring takes place here. -/
def shore (H : SimpleGraph W) (U : Finset W) : Finset W :=
  Finset.univ.filter fun i => ¬Reach H U i

theorem off_shore : a ∉ shore H U ↔ Reach H U a := by
  simp [shore]

theorem on_shore (M : a ∈ U) : a ∈ shore H U := by
  by_contra q
  exact (off_shore.mp q).1 M

theorem under_shore (f : H.Adj a d) (u : a ∈ shore H U) (x : d ∉ shore H U) : a ∈ U := by
  by_contra no
  exact off_shore.mpr (show Reach H U a from ⟨no,d,(off_shore.mp x).1,f⟩) u

theorem edge_shore (f : a ∉ shore H U) : Reach H (shore H U) a := by
  obtain ⟨x,b,y,e⟩ := off_shore.mp f
  exact ⟨f,b,off_shore.mpr ⟨y,a,x,e.symm⟩,e⟩

theorem shore_subset (sub : U ⊆ Y)
    (pair : ∀ i, i ∉ Y → ∃ j, j ∉ Y ∧ H.Adj i j) : shore H U ⊆ Y := by
  intro i m
  by_contra x
  obtain ⟨j,y,e⟩ := pair i x
  exact off_shore.mpr (show Reach H U i from ⟨mt (@sub i) x,j,mt (@sub j) y,e⟩) m

theorem quiet_shore (f : a ∉ shore H U) (q : ¬OpenAt H S U a) :
    ¬OpenAt H S (shore H U) a := by
  rintro ⟨i,e,m,t⟩
  exact q ⟨i,e,under_shore e.symm m f,t⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
