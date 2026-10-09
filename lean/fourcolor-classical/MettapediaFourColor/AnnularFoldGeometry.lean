import MettapediaFourColor.FacialComponentBoundary
import Mettapedia.GraphTheory.Kempe.AnnularFoldSelection

/-! # Planar supply of a useful annular identification

Two consecutive triangular rim cells supply an identification immediately,
or their blocked four-colour pattern gives complementary alternating paths.
The actual spherical collar excludes simultaneous crossings and selects one
whole-component switch. No favourable connection is a supplied hypothesis.
-/

namespace FourColor.AnnularFoldGeometry

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Mettapedia.GraphTheory.Kempe.AnnularFoldSelection
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

variable {V : Type} {W α : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W}
  [Fintype α] [DecidableEq α] {data : Data G}

/-- Every proper four-colouring reaches one of the four specified
identifications in at most one actual switch, from geometry alone. -/
theorem select (collar : FacialComponentBoundary.Collar H data 4)
    (cells : Cells H) (aligned : ∀ i, cells.outer i = collar.port i)
    (cyclic : data.IsVertexwiseCyclic) (connected : G.Connected)
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (small : Fintype.card α ≤ 4) (C : H.Coloring α) :
    ∃ D : H.Coloring α, ∃ h : History C D, h.length ≤ 1 ∧ cells.Foldable D := by
  classical
  by_cases ready : cells.Foldable C
  · exact ⟨C, .refl _, show 0 ≤ 1 from Nat.zero_le _, ready⟩
  · have apart := cells.blocked_complementary small C ready
    have au : C (collar.port 0) = C (cells.outer 0) ∨
        C (collar.port 0) = C (cells.inner 1) :=
      Or.inl (congrArg C (aligned 0).symm)
    have ax : C (collar.port 1) = C (cells.outer 1) ∨
        C (collar.port 1) = C (cells.inner 2) :=
      Or.inl (congrArg C (aligned 1).symm)
    have alternative := collar.connection_alternative cyclic connected planar C
      (C (cells.outer 0)) (C (cells.inner 1))
      (C (cells.outer 1)) (C (cells.inner 2)) apart
      0 1 2 3 (by decide) (by decide) (by decide) au ax
    obtain ⟨D,h,length,fold⟩ := cells.unlock small C ready
      (by simpa only [← aligned 0, ← aligned 1, ← aligned 2, ← aligned 3] using alternative)
    exact ⟨D,h,length.le,fold⟩

end FourColor.AnnularFoldGeometry
