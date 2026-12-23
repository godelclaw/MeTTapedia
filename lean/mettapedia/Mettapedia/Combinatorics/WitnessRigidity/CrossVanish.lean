import Mettapedia.Combinatorics.WitnessRigidity.CrossColumns

/-!
# Background invariance eliminates all off-site interactions

Along an outside line, two sign backgrounds suffice. At the third
background we need only legality. This distinction allows us to test a
horizontal direction even though its third letter is zero.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Cross.Ternary
open Finset Module
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]

variable {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {p w : Word I} {d : Y} {i j : I}

omit [DecidableEq I] in
theorem background.legal (a : background p i) : legal p := by
  intro j
  by_cases t : j = i
  · rw [t,a.1]; decide
  exact (by decide : ∀ u : F × F, u.1 + u.2 ≠ 0 → u ≠ (1,2) ∧ u ≠ (2,1)) _ (a.2 j t)

omit [DecidableEq I] in
theorem expand (d : Y) (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (p w : Word I) :
    eval d L B (p+w) = eval d L B p + jacobian L B p w + B w w := by
  simp only [eval,jacobian,LinearMap.add_apply,LinearMap.flip_apply,map_add]
  abel

theorem test_zero (sep : ∀ x, legal x → ∀ y, ¬ legal y → eval d L B x ≠ eval d L B y)
    (a : legal p) (e : p i = 0) (t : B (upright i) (upright i) = 0) :
    jacobian L B p (upright i) ≠ 0 := by
  have n : ¬legal (p+upright i) := by
    intro g
    apply (g i).1
    simp [upright,e]
    decide
  intro z
  exact sep _ a _ n (by rw [expand,t,z,add_zero,add_zero])

theorem line_of (sep : ∀ x, legal x → ∀ y, ¬ legal y → eval d L B x ≠ eval d L B y)
    (q : quietAt L B i) (a : background p i) (b : background (p+w) i) (g : legal (p-w)) :
    crossTerm B w (horizontal i) = 0 ∧ crossTerm B w (upright i) = 0 := by
  have h : B (upright i) (upright i) = 0 →
      jacobian L B p (upright i) ≠ 0 ∧ jacobian L B (p+w) (upright i) ≠ 0 ∧
      jacobian L B p (upright i) + jacobian L B (p+w) (upright i) ≠ 0 := by
    intro t
    refine ⟨test_zero sep a.legal a.1 t,test_zero sep b.legal b.1 t,?_⟩
    have e : w i = 0 := by simpa [a.1] using b.1
    intro l
    apply test_zero sep g (by simp [e,a.1]) t
    rw [jac_add] at l
    rw [sub_eq_add_neg,jac_add]
    simp only [crossTerm,map_neg,LinearMap.neg_apply] at l ⊢
    linear_combination (norm := abel) third (jacobian L B p (upright i)) - l
  obtain ⟨r,s⟩ := Local.agree (local_test_of q a) (local_test_of q b) h
  rw [jac_add] at r s
  exact ⟨(add_left_cancel (r.symm.trans (add_zero _).symm)),
    (add_left_cancel (s.symm.trans (add_zero _).symm))⟩

def axis (i : I) (b : Bool) : Word I := if b then horizontal i else upright i

/-- Only three backgrounds are needed per direction. -/
theorem axes_of (sep : ∀ x, legal x → ∀ y, ¬ legal y → eval d L B x ≠ eval d L B y)
    (q : quietAt L B i) (ne : j ≠ i) (b c : Bool) :
    crossTerm B (axis j b) (axis i c) = 0 := by
  let p : Word I := fun k => if k = i then 0 else (0,1)
  have a : background p i := ⟨by simp [p],fun k n => by simp [p,n]⟩
  have t : background (p+axis j b) i := by
    constructor
    · cases b <;> simp [p,axis,horizontal,upright,ne.symm]
    intro k n
    by_cases h : k = j
    · subst k
      cases b <;> simp [p,axis,horizontal,upright,ne]
      decide
    cases b <;> simp [p,axis,horizontal,upright,h,n]
  have g : legal (p-axis j b) := by
    intro k
    by_cases h : k = j
    · subst k
      cases b <;> simp [p,axis,horizontal,upright,ne] <;> decide
    cases b <;> simpa [axis,horizontal,upright,h] using a.legal k
  have u := line_of sep q a t g
  cases c
  · exact u.2
  · exact u.1

theorem line (sep : ∀ x, legal x → ∀ y, ¬ legal y → eval d L B x ≠ eval d L B y)
    (q : quiet L B) (a : background p i) (b : background (p+w) i) (g : legal (p-w)) :
    crossTerm B w (horizontal i) = 0 ∧ crossTerm B w (upright i) = 0 :=
  line_of sep (fun c t => q c t i) a b g

theorem axes (sep : ∀ x, legal x → ∀ y, ¬ legal y → eval d L B x ≠ eval d L B y)
    (q : quiet L B) (ne : j ≠ i) (b c : Bool) :
    crossTerm B (axis j b) (axis i c) = 0 :=
  axes_of sep (fun x t => q x t i) ne b c

end Mettapedia.Combinatorics.WitnessRigidity.Cross.Ternary
