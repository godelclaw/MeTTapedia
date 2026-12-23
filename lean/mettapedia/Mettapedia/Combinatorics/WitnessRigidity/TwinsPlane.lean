import Mettapedia.Combinatorics.WitnessRigidity.TwinsShift

/-!
# Restricting the two readings to a vertical plane
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Twins
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord NormalSpace
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I}

def shape (B : Word I →ₗ[F] Word I →ₗ[F] Y) (i j : I) (e : F) : Form Y →ₗ[F] Triple where
  toFun f := (f (E B i i), f (E B j j), e*f (E B i j))
  map_add' f g := by simp [mul_add]
  map_smul' t f := by ext <;> simp [mul_left_comm]

theorem flipSign : ∀ t m n v l e : F, e ≠ 0 →
    readPair t m n v l = readPair t m (e*n) (e*v) l := by decide

def stepPair (i j : I) (e x y : F) : I → F := x • unit i + (e*y) • unit j

theorem step_polar (i j k : I) (e x y : F) (f : Form Y) :
    f (polar B (stepPair i j e x y) k) = x*f (E B i k) + e*y*f (E B j k) := by
  simp only [NormalSpace.polar,stepPair,E,crossTerm,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,up_unit,smul_eq_mul,mul_add]
  ring

theorem slope (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (c : Word I) (i j k : I) (e : F) (f : Form Y) :
    ∃ p q : F, ∀ x y, f (change L B c (stepPair i j e x y) k) = x*p + y*q := by
  refine ⟨f (change L B c (unit i) k), e*f (change L B c (unit j) k),fun x y => ?_⟩
  simp only [stepPair,NormalSpace.change,crossTerm,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

variable [Fintype I]

theorem plane (p : Test d L B) (s : signs c) (h : Link (D L B c) i j)
    {e : F} (ne : e ≠ 0) (o : D L B c j = e • D L B c i)
    (a : focused (A L B c) i j μ) (b : focused (D L B c) i j ν) :
    fits (μ (A L B c i)) (ν (D L B c i)) (shape B i j e μ) (shape B i j e ν) := by
  obtain ⟨l,q,t⟩ := slope L B c i j i e μ
  obtain ⟨r,z,g⟩ := slope L B c i j j e μ
  apply fits_of l q r z
  intro x y
  apply beq_iff_eq.mpr
  apply recognize
  intro v nv
  have E2 : e*e = 1 := (by decide : ∀ e : F, e ≠ 0 → e*e = 1) e ne
  have w := at_two p s h.diff.symm a b (stepPair i j e x y)
    (by intro k u v; simp [stepPair,unit,u,v]) nv
  have xi : stepPair i j e x y i = x := by simp [stepPair,unit,h.diff.symm]
  have yj : stepPair i j e x y j = e*y := by simp [stepPair,unit,h.diff]
  unfold localPair at w
  rw [t,g,xi,yj,← (p.pattern s).same h,o,map_smul,smul_eq_mul,
    flipSign v _ (e * ν (D L B c i)) _ _ e ne] at w
  simp only [step_polar,NormalSpace.swap B j i] at w
  simp only [shape,LinearMap.coe_mk,AddHom.coe_mk]
  rw [← readPair_eq _ _ _ _ _ nv,← readPair_eq _ _ _ _ _ nv]
  convert w using 2 <;> congr 1 <;> ring_nf <;> simp [sq,E2]

end Mettapedia.Combinatorics.WitnessRigidity.Twins
