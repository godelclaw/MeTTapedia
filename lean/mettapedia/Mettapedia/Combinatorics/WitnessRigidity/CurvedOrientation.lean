import Mettapedia.Combinatorics.WitnessRigidity.CurvedLines
import Mettapedia.Combinatorics.WitnessRigidity.MixedEqual

/-!
# Matched columns with the common square in the vertical span
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Curved
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord NormalSpace Twins Anisotropic
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I} {e : F} {α β : Form Y}

def Nonzero (B : Word I →ₗ[F] Word I →ₗ[F] Y) := ∀ i, E B i i ≠ 0

variable [Fintype I]

theorem same (nz : Nonzero B) (p : Test d L B) (s : signs c) (l : Link (D L B c) i j) :
    E B i i = E B j j :=
  (twins p s l).resolve_right (not_or.mpr ⟨nz i,nz j⟩)

theorem orientation (nz : Nonzero B) (p : Test d L B) (s : signs c)
    (l : Link (D L B c) i j) (ne : e ≠ 0) (o : D L B c j = e • D L B c i)
    (g : E B i j ≠ -(e • E B i i)) : ∃ α β, Chart d L B c i j e α β :=
  Mixed.chart p s l (same nz p s l) ne o g

theorem vertical (nz : Nonzero B) (p : Test d L B) (s : signs c)
    (l : Link (D L B c) i j) (ne : e ≠ 0) (o : D L B c j = e • D L B c i)
    (h : E B i i ∈ VSpace L B c) : E B i j = -(e • E B i i) :=
  Mixed.orientation p s l (nz i) (same nz p s l) ne o h

omit [Fintype I] in
theorem move (B : Word I →ₗ[F] Word I →ₗ[F] Y) (L : Word I →ₗ[F] Y)
    (c : Word I) (i j : I) (e t : F)
    (o : D L B c j = e • D L B c i) (g : E B i j = -(e • E B i i)) :
    D L B (rise c i t) j = e • (D L B c i - t • E B i i) := by
  rw [rise_D,o,show crossTerm B (upright i) (upright j) = _ from g,smul_neg,smul_sub,
    smul_comm t e,sub_eq_add_neg]

end Mettapedia.Combinatorics.WitnessRigidity.Curved
