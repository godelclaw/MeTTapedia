import Mettapedia.GraphTheory.FourColor.BranchedCutOpenRepair
import Mettapedia.GraphTheory.FourColor.GoertzelV24PortTanglePhysicalKempeClosure

/-! # A persistent shared-corner constraint on actual Kempe components

A five-step facial closing, together with the three retained rim steps,
forces two exterior port ends to be the same vertex. In every proper colouring
the two port colours differ. When both are active, their physical boundary
mates are each other. This remains true for every later proper colouring;
no successful recolouring history is assumed.

The literal B₀,₀ target is a consumer. This module proves the geometric guard,
not universal repair or occurrence supply.
-/

namespace Mettapedia.GraphTheory.FourColor.SharedCornerKempeGuard

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb
open GoertzelV24PortTangleCutParity
open GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24HexagonPairingTargetAwareBoundary

/-- The closing face identifies the exterior corner literally, not just up to
an adjacency relation. The three readings retain the oriented rim and seam. -/
theorem pentagonal_closing_corner
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (RS : RotationSystem V E) (root left right : RS.D)
    (rim : (RS.phi^[3]) root = right)
    (closing : (RS.phi^[5]) root = root)
    (returning : RS.phi (RS.alpha left) = root) :
    RS.vertOf (RS.alpha right) = RS.vertOf (RS.alpha left) := by
  have last : RS.phi ((RS.phi^[4]) root) = root := by
    simpa only [Function.iterate_succ_apply'] using closing
  have fourth : (RS.phi^[4]) root = RS.alpha left :=
    RS.phi.injective (last.trans returning.symm)
  have join : RS.phi right = RS.alpha left := by
    rw [← rim]
    simpa only [Function.iterate_succ_apply'] using fourth
  calc
    RS.vertOf (RS.alpha right) = RS.vertOf (RS.phi right) :=
      (RS.vert_rho (RS.alpha right)).symm
    _ = RS.vertOf (RS.alpha left) := congrArg RS.vertOf join

section Tangle

universe u
variable {V I P : Type u} (T : PortTangle V I P) (p q : P)
    (corner : T.vert (.inr p) = T.vert (.inr q)) (distinct : p ≠ q)

include corner distinct in
/-- The corner is a geometric condition and applies to every proper field. -/
theorem corner_word_ne (C : Coloring T) (proper : IsProper C) :
    word C p ≠ word C q := by
  exact proper.2 (.inr p) (.inr q) corner (by simpa using distinct)

include corner in
/-- At the shared cubic corner both active ports are on one actual component. -/
theorem corner_connected (C : Coloring T)
    (pair : GoertzelV24HexagonPairingTargetAwareBoundary.TaitColorPair)
    (hp : pairActiveDart C pair (.inr p))
    (hq : pairActiveDart C pair (.inr q)) :
    KempeConnected T C pair (.inr p) (.inr q) :=
  .rel _ _ ⟨hp,hq,Or.inl corner⟩

variable [Fintype V] [Fintype I] [Fintype P]
    [DecidableEq V] [DecidableEq I] [DecidableEq P]

include corner distinct in
/-- Both physical mate readings come from the same colouring and component. -/
theorem corner_mates (cubic : GoertzelV24PortTangleCutParity.IsCubic T) (C : Coloring T)
    (proper : IsProper C)
    (pair : GoertzelV24HexagonPairingTargetAwareBoundary.TaitColorPair)
    (hp : pairActiveDart C pair (.inr p))
    (hq : pairActiveDart C pair (.inr q)) :
    physicalMate T cubic C proper pair p = q ∧
      physicalMate T cubic C proper pair q = p := by
  have linked := corner_connected T p q corner C pair hp hq
  constructor
  · exact (physicalMate_eq_iff_of_active T cubic C proper pair p q hp).2
      ⟨distinct.symm,hq,linked⟩
  · exact (physicalMate_eq_iff_of_active T cubic C proper pair q p hq).2
      ⟨distinct,hp,Relation.EqvGen.symm _ _ linked⟩

end Tangle

section LiteralConsumer

open BranchedCutOpenRepair

def rimRoot : target.D := targetPatch (.inl (3,true))
def leftPort : target.D := targetPatch (.inr 2)
def rightPort : target.D := targetPatch (.inr 1)

theorem actual_rim : (target.phi^[3]) rimRoot = rightPort := by decide +kernel
theorem actual_closing : (target.phi^[5]) rimRoot = rimRoot := by decide +kernel
theorem actual_return : target.phi (target.alpha leftPort) = rimRoot := by decide +kernel

/-- The corner follows from the actual face and seam readings of the target. -/
theorem actual_target_corner :
    target.vertOf (target.alpha rightPort) = target.vertOf (target.alpha leftPort) :=
  pentagonal_closing_corner target rimRoot leftPort rightPort
    actual_rim actual_closing actual_return

theorem seam_vertex : ∀ p,
    target.vertOf (target.alpha (targetPatch (.inr p))) =
      (outside.vert (.inr p)).castLE (by decide) := by
  decide +kernel

theorem actual_corner : outside.vert (.inr 1) = outside.vert (.inr 2) := by
  apply Fin.ext
  have h := actual_target_corner
  change target.vertOf (target.alpha (targetPatch (.inr 1))) =
    target.vertOf (target.alpha (targetPatch (.inr 2))) at h
  rw [seam_vertex 1,seam_vertex 2] at h
  exact congrArg (fun v : Fin 38 => v.val) h

theorem outside_cubic : GoertzelV24PortTangleCutParity.IsCubic outside := by
  unfold GoertzelV24PortTangleCutParity.IsCubic GoertzelV24PortTangleCutParity.dartsAt
  decide +kernel

/-- All proper exterior fields retain this inequality, not only the fixture's
three stored repair stages. -/
theorem every_field_corner (C : Coloring outside) (proper : IsProper C) :
    word C 1 ≠ word C 2 :=
  corner_word_ne outside 1 2 actual_corner (by decide) C proper

/-- The physical matching restriction is valid after any proper recolouring. -/
theorem every_field_mates (C : Coloring outside) (proper : IsProper C)
    (pair : GoertzelV24HexagonPairingTargetAwareBoundary.TaitColorPair)
    (h1 : pairActiveDart C pair (.inr 1))
    (h2 : pairActiveDart C pair (.inr 2)) :
    physicalMate outside outside_cubic C proper pair 1 = 2 ∧
      physicalMate outside outside_cubic C proper pair 2 = 1 :=
  corner_mates outside 1 2 actual_corner (by decide) outside_cubic C proper pair h1 h2

end LiteralConsumer

end Mettapedia.GraphTheory.FourColor.SharedCornerKempeGuard
