import MettapediaFourColor.EulerianTwoStar

/-!
# Facial transport across degree-two deletion

The surviving rim dart replaces the erased rim dart in its exterior
triangle. Conjugating the old face permutation by that one transposition
makes the six erased darts into two complete triangular cycles. Restriction
then leaves every surviving face triangular.
-/

namespace FourColor.EulerianTwoStar

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24OrderedCutFaceReturnProfile PermutationFirstReturnRestriction
open EulerianSphere EulerianDartGeometry

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (two : degree R (R.vertOf d) = 2) (nonbase : 3 < Fintype.card V)

include geometry two nonbase

theorem after_rim_kept : keep R d (R.rho (R.rho (R.alpha d))) := by
  have va := R.no_self_loops d
  have vb : R.vertOf d ≠ R.vertOf (R.alpha (R.rho d)) := by
    simpa only [R.vert_rho] using R.no_self_loops (R.rho d)
  have ab := two_rim_distinct_vertices R geometry d two
  have endpt := outer_edge_target R d geometry two
  have rim := nonbase_rim_distinct R geometry d two nonbase
  have link := (two_triangle_links R geometry d two).2
  intro missing
  simp only [removed,Finset.mem_insert,Finset.mem_singleton] at missing
  rcases missing with eq | eq | eq | eq | eq | eq
  · exact va (by simpa only [R.vert_rho] using (congrArg R.vertOf eq).symm)
  · exact rim (R.rho.injective (eq.trans link.symm))
  · exact va (by simpa only [R.vert_rho] using (congrArg R.vertOf eq).symm)
  · exact ab (by simpa only [R.vert_rho] using congrArg R.vertOf eq)
  · have same := R.rho.injective eq
    have target := congrArg (fun x => R.vertOf (R.alpha x)) same
    rw [R.alpha_involutive,endpt] at target
    exact vb target.symm
  · exact ab (by simpa only [R.vert_rho,endpt] using congrArg R.vertOf eq)

omit nonbase in
theorem erased_successor_cases (x : R.D) (hx : keep R d x)
    (missing : ¬ keep R d (R.rho x)) :
    x = R.alpha (R.rho (R.alpha (R.rho d))) ∨
      R.rho x = R.alpha (R.rho (R.alpha d)) := by
  have member : R.rho x ∈ removed R d := by simpa only [keep,not_not] using missing
  simp only [removed,Finset.mem_insert,Finset.mem_singleton] at member
  rcases member with eq | eq | eq | eq | eq | eq
  · have same := R.rho.injective (eq.trans (two_period R geometry d two).symm)
    exact False.elim (hx (by simp [same,removed]))
  · exact Or.inl (R.rho.injective (eq.trans (two_triangle_links R geometry d two).2.symm))
  · exact False.elim (hx (by simp [R.rho.injective eq,removed]))
  · have same := R.rho.injective (eq.trans (two_triangle_links R geometry d two).1.symm)
    exact False.elim (hx (by simp [same,removed]))
  · exact False.elim (hx (by simp [R.rho.injective eq,removed]))
  · exact Or.inr eq

/-- First return across the two removed darts at the first rim vertex. -/
theorem next_at_first_rim
    (x : EulerianDartDeletion.Dart R (keep R d))
    (at_rim : x.val = R.alpha (R.rho (R.alpha (R.rho d)))) :
    (nextHitPerm R.rho (keep R d) x).val = R.rho (R.rho (R.alpha d)) := by
  let y : EulerianDartDeletion.Dart R (keep R d) :=
    ⟨R.rho (R.rho (R.alpha d)),after_rim_kept R d geometry two nonbase⟩
  have step := (two_triangle_links R geometry d two).2
  have arc : ReturnArc R.rho (keep R d) x.val y.val 3 := by
    refine ⟨by omega,?_,?_⟩
    · change (R.rho ^ 3) x.val = R.rho (R.rho (R.alpha d))
      simp only [at_rim,pow_succ,Perm.mul_apply,pow_zero,Perm.one_apply,step]
    · intro i hi bound
      interval_cases i <;> simp [at_rim,pow_succ,step,keep,removed]
  exact congrArg Subtype.val (nextHit_eq_of_returnArc R.rho (keep R d) x y arc)

/-- First return across the two removed darts at the second rim vertex. -/
theorem next_at_second_rim
    (x : EulerianDartDeletion.Dart R (keep R d))
    (at_rim : R.rho x.val = R.alpha (R.rho (R.alpha d))) :
    (nextHitPerm R.rho (keep R d) x).val = R.rho (R.alpha (R.rho d)) := by
  let y : EulerianDartDeletion.Dart R (keep R d) := outer R d geometry two nonbase
  have step := (two_triangle_links R geometry d two).1
  have arc : ReturnArc R.rho (keep R d) x.val y.val 3 := by
    refine ⟨by omega,?_,?_⟩
    · change (R.rho ^ 3) x.val = R.rho (R.alpha (R.rho d))
      simp only [pow_succ,Perm.mul_apply,pow_zero,Perm.one_apply,at_rim,step]
    · intro i hi bound
      interval_cases i <;> simp [pow_succ,at_rim,step,keep,removed]
  exact congrArg Subtype.val (nextHit_eq_of_returnArc R.rho (keep R d) x y arc)

omit geometry two nonbase in
def rimSwap : Perm R.D :=
  Equiv.swap (R.alpha (R.rho (R.alpha d))) (R.rho (R.alpha (R.rho d)))

omit geometry two nonbase in
def exchangedFace : Perm R.D := rimSwap R d * R.phi * rimSwap R d

private theorem erased_rim_ne_retained :
    R.alpha (R.rho (R.alpha d)) ≠ R.rho (R.alpha (R.rho d)) := by
  intro same
  exact nonbase_rim_distinct R geometry d two nonbase
    (by simpa only [R.alpha_involutive] using congrArg R.alpha same)

theorem face_conjugate (x : EulerianDartDeletion.Dart R (keep R d)) :
    ((reduced R d geometry two nonbase).phi x).val = exchangedFace R d x.val := by
  let e := R.alpha (R.rho (R.alpha d))
  let f := R.rho (R.alpha (R.rho d))
  have different : e ≠ f := erased_rim_ne_retained R d geometry two nonbase
  have xe : x.val ≠ e := by
    intro same
    exact x.property (by simp [same,e,removed])
  let across : EulerianDartDeletion.Dart R (keep R d) :=
    ⟨R.alpha x.val,keep_closed R d x.val x.property⟩
  change (nextHitPerm R.rho (keep R d) across).val =
    Equiv.swap e f (R.phi (Equiv.swap e f x.val))
  by_cases xf : x.val = f
  · have first : across.val = R.alpha (R.rho (R.alpha (R.rho d))) :=
      congrArg R.alpha xf
    rw [next_at_first_rim R d geometry two nonbase across first,xf,
      Equiv.swap_apply_right]
    have target := after_rim_kept R d geometry two nonbase
    have ne_e : R.rho (R.rho (R.alpha d)) ≠ e := by
      intro same
      exact target (by simp [same,e,removed])
    have ne_f : R.rho (R.rho (R.alpha d)) ≠ f := by
      intro same
      have ab := two_rim_distinct_vertices R geometry d two
      exact ab (by simpa only [f,R.vert_rho] using congrArg R.vertOf same)
    change R.rho (R.rho (R.alpha d)) = Equiv.swap e f (R.rho (R.alpha e))
    dsimp [e]
    rw [R.alpha_involutive]
    exact (Equiv.swap_apply_of_ne_of_ne ne_e ne_f).symm
  · rw [Equiv.swap_apply_of_ne_of_ne xe xf]
    by_cases reaches : R.phi x.val = e
    · have step : R.rho across.val = R.alpha (R.rho (R.alpha d)) := reaches
      rw [next_at_second_rim R d geometry two nonbase across step,reaches,
        Equiv.swap_apply_left]
    · have survives : keep R d (R.rho across.val) := by
        by_contra erased
        rcases erased_successor_cases R d geometry two across.val across.property erased
          with equal | equal
        · apply xf
          have same := congrArg R.alpha equal
          simpa only [across,R.alpha_involutive] using same
        · exact reaches equal
      rw [nextHit_apply_of_step R.rho (keep R d) across survives]
      have avoids : R.phi x.val ≠ f := by
        intro same
        have previous : x.val = R.rho d := R.phi.injective same
        exact x.property (by simp [previous,removed])
      exact (Equiv.swap_apply_of_ne_of_ne reaches avoids).symm

omit two nonbase in
theorem exchanged_cube (x : R.D) :
    exchangedFace R d (exchangedFace R d (exchangedFace R d x)) = x := by
  simp only [exchangedFace,Perm.mul_apply,rimSwap,Equiv.swap_apply_self]
  rw [triangular R geometry]
  exact Equiv.swap_apply_self _ _ x

/-- The deletion's actual facial permutation still has period three. -/
theorem triangular_reduced (x : (reduced R d geometry two nonbase).D) :
    (reduced R d geometry two nonbase).phi
      ((reduced R d geometry two nonbase).phi
        ((reduced R d geometry two nonbase).phi x)) = x := by
  apply Subtype.ext
  have h0 := face_conjugate R d geometry two nonbase x
  have h1 := face_conjugate R d geometry two nonbase
    ((reduced R d geometry two nonbase).phi x)
  have h2 := face_conjugate R d geometry two nonbase
    ((reduced R d geometry two nonbase).phi ((reduced R d geometry two nonbase).phi x))
  exact h2.trans ((congrArg (exchangedFace R d) h1).trans
    ((congrArg (fun y => exchangedFace R d (exchangedFace R d y)) h0).trans
      (exchanged_cube R d geometry x.val)))

theorem triangles_reduced : ∀ f :
    GoertzelV24FaceOrbitIncidence.OrbitFace (reduced R d geometry two nonbase),
    (GoertzelV24FaceOrbitIncidence.orbitFaceDarts (reduced R d geometry two nonbase) f).card = 3 :=
  triangles_of_cube _ (triangular_reduced R d geometry two nonbase)

end
end FourColor.EulerianTwoStar
