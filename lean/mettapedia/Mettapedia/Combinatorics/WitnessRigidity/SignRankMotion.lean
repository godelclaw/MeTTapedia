import Mettapedia.Combinatorics.WitnessRigidity.SignRankTriangle

/-!
# Cancellation outside three sites
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.SignRank
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord Mettapedia.Combinatorics.WitnessRigidity.NormalSpace Twins Detach
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I}
  {α β : Form Y} {k l : I}
variable [Fintype I]
variable {e b : F}

def motion (i j k : I) (e b x y z : F) : I → F :=
  x • unit i + (e*y) • unit j + (b*z) • unit k

omit [Fintype I] in
theorem expansion (i j k l : I) (e b x y z : F) (f : Form Y) :
    f (polar B (motion i j k e b x y z) l) =
      x*f (E B i l) + e*y*f (E B j l) + b*z*f (E B k l) := by
  simp only [NormalSpace.polar,motion,E,crossTerm,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,up_unit,smul_eq_mul,mul_add]
  ring

omit [Fintype I] in
theorem linear (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (c : Word I) (i j k l : I) (e b : F) (μ : Form Y) :
    ∃ p q u : F, ∀ x y z, μ (NormalSpace.change L B c (motion i j k e b x y z) l) =
      x*p+y*q+z*u := by
  refine ⟨μ (NormalSpace.change L B c (unit i) l), e*μ (NormalSpace.change L B c (unit j) l),
    b*μ (NormalSpace.change L B c (unit k) l),fun x y z => ?_⟩
  simp only [motion,NormalSpace.change,crossTerm,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem Triangle.cancel (h : Triangle d L B c i j k μ β e b) (x y z : F)
    {t : F} (n : t ≠ 0) :
    let w := motion i j k e b x y z
    localPair μ β L B c w i t + localPair μ β L B c w j t + localPair μ β L B c w k t = 0 := by
  intro w
  let f (l : I) := localPair μ β L B c w l t
  have pair : ∑ l ∈ ({k,i,j} : Finset I), f l = f i+f j+f k := by
    rw [sum_insert (by simp [h.ki,h.kj]),sum_pair h.link.diff.symm,add_comm]
  change f i + f j + f k = 0
  rw [← pair]
  apply Eq.trans _ (Twins.total h.test h.sign μ β w n)
  apply sum_subset (subset_univ _)
  intro l _ r
  simp only [mem_insert,mem_singleton,not_or] at r
  have a : w l = 0 := by simp [w,motion,unit,r.1,r.2.1,r.2.2]
  simp only [f,localPair,h.radial,a,zero_mul,add_zero,h.rest l r.2.1 r.2.2]
  exact (by decide : ∀ t x y : F, readPair t 0 0 x y = 0) _ _ _

theorem Triangle.zero (h : Triangle d L B c i j k μ β e b) : E B k k = 0 :=
  (Mixed.interaction h.test h.ki.symm (fun g => h.nb (by rw [← h.side,g,map_zero]))).2

end Mettapedia.Combinatorics.WitnessRigidity.SignRank
