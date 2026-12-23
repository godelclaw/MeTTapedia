import Mettapedia.Combinatorics.WitnessRigidity.UniversalProbeSquare

/-!
# The hidden square changes the rank condition exactly when nonconstant
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
open scoped Classical
open Finset Cross Cross.Ternary Turn LocalProbe
variable {I : Type*} [DecidableEq I] {a : F} {f : Word I →ₗ[F] F} {i : I} {x : Word I}

theorem quiet_base (I : Type*) [DecidableEq I] :
    Ternary.quiet (slope 0 (0 : Word I →ₗ[F] F)) (form 0) := by
  intro c s i
  have g (z : F × F) (e : scalar (c i) z = 0) :
      jacobian (slope 0 0) (form 0) c (Pi.single i z) = 0 := by
    rw [derivative]
    apply Prod.ext
    · funext j
      by_cases n : j = i
      · simp [n,e]
      simp [n,scalar]
    simp
  rcases (by decide : ∀ z : F × F, z.1+z.2 ≠ 0 →
    scalar z (1,-1) = 0 ∨ scalar z z = 0) _ (s i) with h|h
  · exact Or.inl (g _ h)
  exact Or.inr (g _ h)

theorem radial_zero (q : Ternary.quiet (slope a f) (form f)) (s : signs x)
    (h : (x i).1 ≠ 0) (n : f (ray x i) ≠ 0) : a + f x = 0 := by
  have v : D (slope a f) (form f) x i ≠ 0 := by
    intro e
    change jacobian _ _ _ (upright i) = 0 at e
    rw [derivative] at e
    have r := congrArg (fun y : Output I => y.1 i) e
    have t : 2 * (x i).1 = 0 := by simpa [scalar,upright] using r
    exact mul_ne_zero (by decide) h t
  have e := (q x s i).resolve_left v
  change jacobian _ _ _ (ray x i) = 0 at e
  rw [derivative] at e
  have u : 2*(a+f x)*f (ray x i) = 0 := congrArg Prod.snd e
  exact (mul_eq_zero.mp ((mul_eq_zero.mp u).resolve_right n)).resolve_left (by decide)

theorem ray_killed (q : Ternary.quiet (slope a f) (form f)) (s : signs x)
    (h : (x i).1 ≠ 0) : f (ray x i) = 0 := by
  by_contra n
  have r : ray (Turn.flip x i) i = -ray x i := by
    funext j
    by_cases g : j = i <;> simp [Turn.flip,ray,g,twice]
  have k : (Turn.flip x i i).1 ≠ 0 := by simp [Turn.flip,ray,twice,h]
  have e := radial_zero q (flip_signs s i) k (by simpa [r] using n)
  rw [Turn.flip,map_add,← add_assoc,radial_zero q s h n,zero_add] at e
  exact n e

variable [Fintype I]

theorem square_iff : Test (offset I a) (slope a f) (form f) ↔ f = 0 := by
  constructor
  · intro p
    have q : Ternary.quiet (slope a f) (form f) :=
      fun c s i => SignRank.quiet p i c s
    have g (i : I) (z : F × F) (e : z.1 ≠ 0) (t : z.1+z.2 ≠ 0) :
        f (Pi.single i z) = 0 :=
      ray_killed q (x := anchor z) (i := i) (fun _ => t) e
    apply LinearMap.ext
    intro w
    have u : w = ∑ j, Detach.slot j ((w j).1 + (w j).2,(w j).1) := by
      funext j
      simp [Detach.slot,Finset.sum_apply,Pi.single_apply]
    rw [u,map_sum,LinearMap.zero_apply]
    apply sum_eq_zero
    intro j _
    have b := g j (1,0) (by decide) (by decide)
    have c := g j (1,1) (by decide) (by decide)
    have e : Pi.single j ((1,1) : F × F) = Pi.single j (1,0) + horizontal j := by
      funext k
      by_cases h : k = j <;> simp [horizontal,h]
    rw [e,map_add,b,zero_add] at c
    have t : upright j = Pi.single j (1,0) - horizontal j := by
      funext k
      by_cases h : k = j <;> simp [upright,horizontal,h]
    simp [Detach.slot_eq,t,b,c]
  rintro rfl
  refine ⟨separates _ _,SignRank.rank_of_quiet ?_⟩
  have e : slope a (0 : Word I →ₗ[F] F) = slope 0 0 := by ext <;> simp [slope]
  rw [e]
  exact quiet_base I

end Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
