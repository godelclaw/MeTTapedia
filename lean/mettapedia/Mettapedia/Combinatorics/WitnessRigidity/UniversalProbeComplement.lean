import Mettapedia.Combinatorics.WitnessRigidity.UniversalProbeFans

/-!
# Quietness of both extensions forces a scalar derivative to vanish
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
open scoped Classical
open Finset Cross Cross.Ternary Turn LocalProbe
variable {I : Type*} [DecidableEq I] [Fintype I] {t a : F}
  {f : Word I →ₗ[F] F} {B : Word I →ₗ[F] Word I →ₗ[F] F} {x : Word I}

theorem reference (I : Type*) [DecidableEq I] [Fintype I] (t : F) (e : t ≠ 0) :
    Test ((0,0) : Target I) (join 0) (attach t 0) := by
  refine ⟨fan_sep _ _ _ _,SignRank.rank_of_quiet ?_⟩
  intro x s i
  have v : t * totalAt x i ≠ 0 := mul_ne_zero e (s i)
  change D _ _ _ _ = 0 ∨ A _ _ _ _ = 0
  rw [fan_vertical,fan_radial]
  rcases (by decide : ∀ u : F, u ≠ 0 → 1+u = 0 ∨ 1-u = 0) _ v with z|z
  · left
    simp [z,D,Ternary.vertical,jacobian]
  right
  simp [z,A,radial,jacobian]

theorem complementary
    (p : ∀ t : F, t ≠ 0 → Test (0,a) (join f) (attach t B)) (s : signs x) (i : I) :
    D f B x i = 0 ∧ A f B x i = 0 := by
  have h : totalAt x i ≠ 0 := s i
  have n : ray x i ≠ 0 := by
    intro e
    have r : x i = 0 := by simpa [ray] using congrFun e i
    exact h (by simp [totalAt,r])
  have u : upright i ≠ 0 := by intro e; simpa [upright] using congrFun e i
  have g (t : F) (k : t ≠ 0) := SignRank.quiet (p t k) i x s
  have e := g (totalAt x i) h
  have b := g (-totalAt x i) (neg_ne_zero.mpr h)
  change D _ _ _ _ = 0 ∨ A _ _ _ _ = 0 at e b
  rw [fan_vertical,fan_radial] at e b
  have r := (by decide : ∀ t : F, t ≠ 0 → t*t = 1) _ h
  have w : (1:F)+1 ≠ 0 := by decide
  have l : (1:F)- -1 ≠ 0 := by decide
  constructor
  · exact congrArg Prod.snd (b.resolve_right (fun k =>
      (smul_ne_zero l n) (by simpa only [neg_mul,r,Prod.fst_zero] using congrArg Prod.fst k)))
  exact congrArg Prod.snd (e.resolve_left (fun k =>
    (smul_ne_zero w u) (by simpa only [r,Prod.fst_zero] using congrArg Prod.fst k)))

theorem complementary_zero
    (p : ∀ t : F, t ≠ 0 → Test (0,a) (join f) (attach t B)) (c : Word I) :
    jacobian f B c = 0 := by
  have g (x : Word I) (s : signs x) : jacobian f B x = 0 := by
    apply LinearMap.ext
    intro y
    have e (i : I) : ∃ t b : F, y i = t • x i + b • ((1,-1) : F × F) :=
      (by decide : ∀ z w : F × F, z.1+z.2 ≠ 0 →
        ∃ t b : F, w = t • z + b • ((1,-1) : F × F)) _ _ (s i)
    choose t b v using e
    have d : y = move x t b := funext v
    rw [d,move_sum,LinearMap.zero_apply]
    apply sum_eq_zero
    intro i _
    have h := complementary p s i
    change t i • A f B x i + b i • D f B x i = _
    rw [h.1,h.2,smul_zero,smul_zero,zero_add]
  have z : jacobian (0 : Word I →ₗ[F] F) 0 c = 0 := by
    apply LinearMap.ext
    intro w
    simp [jacobian]
  refine Eq.trans (determine (frame_spans I) ?_ c) z
  intro j
  rw [g _ (frame_signs _)]
  apply LinearMap.ext
  intro w
  simp [jacobian]

end Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
