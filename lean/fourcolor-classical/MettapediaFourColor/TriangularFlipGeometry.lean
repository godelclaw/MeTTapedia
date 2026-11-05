import MettapediaFourColor.TriangularFlipNative

/-!
# Spherical geometry and parity of an actual diagonal flip

All old edges except the named diagonal survive literally. A two-edge
route replaces that diagonal for connectedness. The dart and edge
carriers are unchanged, so triangularity preserves the Euler count.
Exactly the four distinct corners change degree parity.
-/

namespace FourColor.TriangularFlip

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor EulerianSphere EulerianDartGeometry
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open PermutationCycleTransfer

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (distinct : Function.Injective (corner R d))

include geometry distinct

theorem flip_label_away (x : R.D) (forward : x ≠ d) (backward : x ≠ R.alpha d) :
    flipLabel R d x = R.vertOf x := by
  rw [flipLabel_eq R d geometry distinct]
  simp only [forward, backward, ite_false]

theorem retained_edge (x : R.D) (forward : x ≠ d) (backward : x ≠ R.alpha d) :
    (rotationPrimalGraph (flipped R d geometry distinct)).Adj
      (R.vertOf x) (R.vertOf (R.alpha x)) := by
  have reverseForward : R.alpha x ≠ d := by
    intro same
    apply backward
    simpa only [R.alpha_involutive] using congrArg R.alpha same
  have reverseBackward : R.alpha x ≠ R.alpha d := fun same => forward (R.alpha.injective same)
  exact ⟨x, flip_label_away R d geometry distinct x forward backward,
    flip_label_away R d geometry distinct (R.alpha x) reverseForward reverseBackward⟩

theorem retained_rim (i : Fin 6) (forward : i ≠ 0) (backward : i ≠ 3) :
    (rotationPrimalGraph (flipped R d geometry distinct)).Adj
      (corner R d (sourceIndex i)) (corner R d (targetIndex i)) := by
  have h := retained_edge R d geometry distinct (chart R d i)
    (fun same => forward ((chart_injective R d geometry distinct) same))
    (fun same => backward ((chart_injective R d geometry distinct) same))
  rwa [chart_source, chart_target R d geometry] at h

theorem diagonal_route :
    (rotationPrimalGraph (flipped R d geometry distinct)).Reachable
      (corner R d 0) (corner R d 1) := by
  have first := retained_rim R d geometry distinct 2 (by decide) (by decide)
  have last := retained_rim R d geometry distinct 1 (by decide) (by decide)
  change (rotationPrimalGraph (flipped R d geometry distinct)).Adj (corner R d 2) (corner R d 0) at first
  change (rotationPrimalGraph (flipped R d geometry distinct)).Adj (corner R d 1) (corner R d 2) at last
  exact first.symm.reachable.trans last.symm.reachable

theorem old_edge_reachable (x : R.D) :
    (rotationPrimalGraph (flipped R d geometry distinct)).Reachable
      (R.vertOf x) (R.vertOf (R.alpha x)) := by
  by_cases forward : x = d
  · subst x
    exact diagonal_route R d geometry distinct
  · by_cases backward : x = R.alpha d
    · subst x
      rw [R.alpha_involutive]
      exact (diagonal_route R d geometry distinct).symm
    · exact (retained_edge R d geometry distinct x forward backward).reachable

theorem flipped_connected : (rotationPrimalGraph (flipped R d geometry distinct)).Connected := by
  let : Nonempty V := ⟨R.vertOf R.outer⟩
  constructor
  intro u v
  have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (geometry.connected u v)
  induction path with
  | refl => exact .rfl
  | tail _ edge ih =>
    obtain ⟨x, rfl, rfl⟩ := edge
    exact ih.trans (old_edge_reachable R d geometry distinct x)

theorem flipped_spherical : Geometry (flipped R d geometry distinct) := by
  have triangles := triangles_of_cube (flipped R d geometry distinct)
    (flipped_triangular R d geometry distinct)
  have oldCount := EulerianSphere.dart_count R geometry
  have newCount : Fintype.card R.D =
      3 * Fintype.card (OrbitFace (flipped R d geometry distinct)) := by
    calc
      _ = ∑ f : OrbitFace (flipped R d geometry distinct),
          (orbitFaceDarts (flipped R d geometry distinct) f).card :=
        (sum_card_orbitFaceDarts_eq_card_darts _).symm
      _ = ∑ _f : OrbitFace (flipped R d geometry distinct), 3 :=
        Finset.sum_congr rfl (fun f _ => triangles f)
      _ = _ := by simp [Nat.mul_comm]
  have faces : Fintype.card (OrbitFace (flipped R d geometry distinct)) = Fintype.card (OrbitFace R) := by
    omega
  exact ⟨flipped_connected R d geometry distinct, flipped_cyclic R d geometry distinct,
    by rw [faces]; exact geometry.euler, triangles⟩

theorem degree_balance (v : V) :
    degree (flipped R d geometry distinct) v +
      (if corner R d 0 = v then 1 else 0) + (if corner R d 1 = v then 1 else 0) =
    degree R v + (if corner R d 2 = v then 1 else 0) +
      (if corner R d 3 = v then 1 else 0) := by
  have first := movedLabel_count R.vertOf (input R d 3) (input R d 1) v
  have second := movedLabel_count (firstLabel R d) (input R d 0) (input R d 4) v
  have first0 : firstLabel R d (input R d 0) = corner R d 1 := by
    have away : input R d 0 ≠ input R d 3 :=
      fun h => (by decide : (0 : Fin 6) ≠ 3) ((input_injective R d geometry distinct) h)
    simp only [firstLabel, movedLabel, away, ite_false]
    exact chart_target R d geometry 0
  have first4 : firstLabel R d (input R d 4) = corner R d 3 := by
    have away : input R d 4 ≠ input R d 3 :=
      fun h => (by decide : (4 : Fin 6) ≠ 3) ((input_injective R d geometry distinct) h)
    simp only [firstLabel, movedLabel, away, ite_false]
    exact chart_target R d geometry 4
  change (Finset.univ.filter fun x => flipLabel R d x = v).card +
    (if firstLabel R d (input R d 0) = v then 1 else 0) =
    (Finset.univ.filter fun x => firstLabel R d x = v).card +
      (if firstLabel R d (input R d 4) = v then 1 else 0) at second
  rw [first0, first4] at second
  have src : R.vertOf (input R d 3) = corner R d 0 := chart_target R d geometry 3
  have dst : R.vertOf (input R d 1) = corner R d 2 := chart_target R d geometry 1
  rw [src, dst] at first
  change (Finset.univ.filter fun x => flipLabel R d x = v).card + _ + _ =
    (Finset.univ.filter fun x => R.vertOf x = v).card + _ + _
  change (Finset.univ.filter fun x => firstLabel R d x = v).card + _ = _ at first
  omega

theorem degree_parity (v : V) :
    degree (flipped R d geometry distinct) v % 2 =
      (degree R v + (if corner R d 0 = v then 1 else 0) +
        (if corner R d 1 = v then 1 else 0) +
        (if corner R d 2 = v then 1 else 0) +
        (if corner R d 3 = v then 1 else 0)) % 2 := by
  have balance := degree_balance R d geometry distinct v
  omega

end
end FourColor.TriangularFlip
