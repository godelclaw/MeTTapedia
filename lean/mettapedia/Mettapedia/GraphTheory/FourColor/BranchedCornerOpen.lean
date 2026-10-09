import Mettapedia.GraphTheory.FourColor.BranchedCornerDual
import Mettapedia.GraphTheory.FourColor.OpenTangleClosedWitness
import Mathlib.Logic.Equiv.Fin.Rotate

/-! # The literal cyclic open branched patch

The open representation retains the exact cubic stars already checked in the
dual bridge. Its colouring reduct is the same patch, so closed sewing consumes
the complete witness without changing either chord or any boundary coordinate.
-/

namespace Mettapedia.GraphTheory.FourColor.BranchedCornerOpen

open GoertzelV24OpenTangleComposition
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open BranchedCornerDual

def rho : Equiv.Perm Dart :=
  (coords.trans (Equiv.prodCongr (Equiv.refl (Fin 13)) (finRotate 3))).trans coords.symm

def openPatch : OpenTangleData (Fin 13) Interior (Fin 7) where
  interiorVert d := vertex (.inl d)
  boundaryVert := portVertex
  interiorAlpha := {
    toFun := patch.alpha
    invFun := patch.alpha
    left_inv := patch.alpha_involutive
    right_inv := patch.alpha_involutive }
  interiorAlpha_involutive := patch.alpha_involutive
  interiorAlpha_fixfree := patch.alpha_fixfree
  rho := rho
  vert_rho := by decide +kernel
  interior_no_self_loops := patch.no_self_loops
  outer := .inr 0

theorem vert (d : Dart) : openPatch.vertOf d = patch.vert d := by
  cases d <;> rfl

theorem reduct : ofOpenTangleData openPatch = patch := by
  unfold ofOpenTangleData openPatch patch
  congr 1
  funext d
  cases d <;> rfl

/-- Every cyclic star follows its retained order, including the shared corner. -/
theorem rho_at_star : ∀ v s, rho (star (v,s)) = star (v,s+1) := by decide +kernel

theorem color (c : Coloring patch) (proper : IsProper c) :
    OpenTangleClosedWitness.IsColor openPatch c.color := by
  refine ⟨c.invariant,?_,proper.1⟩
  intro d e hv hn
  rw [vert,vert] at hv
  exact proper.2 d e hv hn

end Mettapedia.GraphTheory.FourColor.BranchedCornerOpen
