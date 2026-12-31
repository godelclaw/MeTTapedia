import MettapediaFourColor.TriangleInkBalance

/-!
# The common sign of all assignments with the same number of collapsed edges
-/
namespace FourColor.TriangleInk
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24StellarDualStructure EulerianSphere
open SphericalTurns EdgeTurn GoertzelV24FaceDualConnectedness
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (geo : Geometry R)

def reverse (a b : K) : F2 := if b - a = 2 then 1 else 0

def fee (a : K) (m : Bool) (x : F2) : F2 :=
  if m ∨ a = 2 then 0 else x

theorem across : ∀ a b c i j k, Cell a b c i j k →
    ∀ x y, x + y = cross a → fee a i x + fee a i y = (unitAt a : F2) := by
  decide +kernel

theorem around : ∀ a b c i j k, Cell a b c i j k →
    ∀ x y z, x + y = cross a → y + z = cross b → z + x = cross c →
      fee a i x + fee b j y + fee c k z = reverse a b := by decide +kernel

def parity (x : E → K) : F2 :=
  ∑ d, reverse (x (R.edgeOf d)) (x (R.edgeOf (R.phi d)))

include geo in
/-- It is enough to know the two side bits on every edge.
Each triangle is read from all three corners, an odd multiplicity. -/
theorem parity_from_bits {x m} (h : Marked R x m) {p} (u : Bits R x p) :
    parity R x = (∑ e, unitAt (x e) : ℕ) := by
  let charge (d : R.D) := fee (x (R.edgeOf d)) (m (R.edgeOf d)) (p (R.vertOf d))
  have edge := edge_sum R charge (fun e => (unitAt (x e) : F2)) (by
    intro d
    dsimp only [charge]
    rw [R.edge_alpha]
    exact across _ _ _ _ _ _ (h d) _ _ (u d))
  have next (d : R.D) : p (R.vertOf d) + p (R.vertOf (R.phi d)) = cross (x (R.edgeOf d)) := by
    change p _ + p (R.vertOf (R.rho (R.alpha d))) = _
    rw [R.vert_rho]
    exact u d
  let turn (d : R.D) := reverse (x (R.edgeOf d)) (x (R.edgeOf (R.phi d)))
  have triangle := triangle_sum R charge turn (by
    intro d
    have last := next (R.phi (R.phi d))
    rw [EulerianDartGeometry.triangular R geo] at last
    exact around _ _ _ _ _ _ (h d) _ _ _ (next d) (next _) last)
  change ∑ d, turn d = _
  rw [← triangle,zmod2_add_self,zero_add,edge,Nat.cast_sum]

include geo in
/-- The sign changes once per removed pair. The number of possible
assignments and the sizes of their two-colour loops are unrestricted. -/
theorem common_sign {x m} (h : Marked R x m) :
    parity R x = ((Fintype.card R.D / 6 - ∑ e, count (m e) : ℕ) : F2) := by
  obtain ⟨p,hp⟩ := bits R geo h
  rw [parity_from_bits R geo h hp]
  exact congrArg Nat.cast (by have := balance R h; omega)

end
end FourColor.TriangleInk
