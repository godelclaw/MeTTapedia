import Mettapedia.Combinatorics.WitnessRigidity.UniversalProbeAdaptive

/-!
# Two separating families with complementary derivative directions
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
open scoped Classical
open Finset Cross Cross.Ternary Turn LocalProbe
variable {I : Type*} [DecidableEq I] [Fintype I] {t a : F}
  {f : Word I →ₗ[F] F} {B : Word I →ₗ[F] Word I →ₗ[F] F} {x : Word I}

abbrev Target (I : Type*) := Word I × F
def totalAt (x : Word I) (i : I) := (x i).1+(x i).2

def join (f : Word I →ₗ[F] F) : Word I →ₗ[F] Target I := LinearMap.id.prod f

def attach (t : F) (B : Word I →ₗ[F] Word I →ₗ[F] F) :
    Word I →ₗ[F] Word I →ₗ[F] Target I :=
  LinearMap.mk₂ F (fun x y => (fun i => (t*totalAt x i) • y i,B x y))
    (by intros; ext <;> simp [totalAt] <;> ring)
    (by intros; ext <;> simp [totalAt] <;> ring)
    (by intros; ext <;> simp [totalAt])
    (by intros; ext <;> simp [totalAt] <;> ring)

omit [DecidableEq I] [Fintype I] in
theorem fan_eval (t a : F) (f : Word I →ₗ[F] F) (B : Word I →ₗ[F] Word I →ₗ[F] F)
    (x : Word I) : eval (0,a) (join f) (attach t B) x =
      (fun i => (1+t*totalAt x i) • x i, eval a f B x) := by
  ext <;> simp [eval,join,attach] <;> ring

omit [DecidableEq I] [Fintype I] in
theorem fan_sep (t a : F) (f : Word I →ₗ[F] F) (B : Word I →ₗ[F] Word I →ₗ[F] F) :
    ∀ x, legal x → ∀ y, ¬legal y →
      eval (0,a) (join f) (attach t B) x ≠ eval (0,a) (join f) (attach t B) y := by
  intro x h y k e
  apply k
  intro i
  rw [fan_eval,fan_eval] at e
  exact (by decide +kernel : ∀ (u : F) (z w : F × F), z ≠ (1,2) ∧ z ≠ (2,1) →
    (1+u*(z.1+z.2)) • z = (1+u*(w.1+w.2)) • w → w ≠ (1,2) ∧ w ≠ (2,1))
    t _ _ (h i) (congrArg (fun q : Target I => q.1 i) e)

omit [DecidableEq I] [Fintype I] in
theorem fan_jac (t : F) (f : Word I →ₗ[F] F) (B : Word I →ₗ[F] Word I →ₗ[F] F)
    (x w : Word I) : jacobian (join f) (attach t B) x w =
      (fun i => (1+t*totalAt x i) • w i + (t*totalAt w i) • x i, jacobian f B x w) := by
  ext <;> simp [jacobian,join,attach] <;> ring

omit [Fintype I] in
theorem fan_vertical (t : F) (f : Word I →ₗ[F] F) (B : Word I →ₗ[F] Word I →ₗ[F] F)
    (x : Word I) (i : I) : D (join f) (attach t B) x i =
    ((1+t*totalAt x i) • upright i, D f B x i) := by
  change jacobian _ _ _ (upright i) = _
  rw [fan_jac]
  refine Prod.ext ?_ rfl
  funext j
  by_cases n : j = i <;> simp [upright,totalAt,n]

omit [Fintype I] in
theorem fan_radial (t : F) (f : Word I →ₗ[F] F) (B : Word I →ₗ[F] Word I →ₗ[F] F)
    (x : Word I) (i : I) : A (join f) (attach t B) x i =
    ((1-t*totalAt x i) • ray x i, A f B x i) := by
  change jacobian _ _ _ (ray x i) = _
  rw [fan_jac]
  refine Prod.ext ?_ rfl
  funext j
  by_cases n : j = i
  · subst j
    simp only [ray,Pi.single_eq_same,Pi.smul_apply,totalAt,← add_smul]
    rw [add_assoc,twice,sub_eq_add_neg]
  simp [ray,totalAt,n]

end Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
