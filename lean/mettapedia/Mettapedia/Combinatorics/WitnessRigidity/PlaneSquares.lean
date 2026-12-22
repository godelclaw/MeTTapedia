import Mettapedia.Combinatorics.WitnessRigidity.PlaneParallel

/-!
# A plane of displacements with independent square values

Two independent squares force a pair consisting of a nonzero square
and a mixed product independent of it. A functional killing the
square isolates the linear coefficient along its direction.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Plane
open Finset Module Peirce Mettapedia.Combinatorics.WitnessRigidity.Flag
open scoped Classical

variable {V Y : Type*} [AddCommGroup V] [Module F V] [AddCommGroup Y] [Module F Y]
  {K T : Submodule F V} {B : V →ₗ[F] V →ₗ[F] Y}

theorem separate {x z : Y} (t : x ∉ Submodule.span F {z}) :
    ∃ p : Y →ₗ[F] F, p z = 0 ∧ p x = 1 := by
  let U := Submodule.span F {z}
  have n : U.mkQ x ≠ 0 := mt (Submodule.Quotient.mk_eq_zero U).mp t
  obtain ⟨l,r⟩ := dual n
  exact ⟨l.comp U.mkQ,by
    rw [LinearMap.comp_apply,show U.mkQ z = 0 from (Submodule.Quotient.mk_eq_zero U).mpr
      (Submodule.mem_span_singleton.mpr ⟨1,one_smul _ _⟩),map_zero],r⟩

def Two (K : Submodule F V) (B : V →ₗ[F] V →ₗ[F] Y) : Prop :=
  ∃ x ∈ K, ∃ y ∈ K, B x x ≠ 0 ∧ B y y ∉ Submodule.span F {B x x}

theorem Two.mixed (q : Two K B) (h : ∀ a b, B a b = B b a) :
    ∃ v ∈ K, ∃ u ∈ K, B v v ≠ 0 ∧ B u v ∉ Submodule.span F {B v v} := by
  obtain ⟨x,i,y,j,n,t⟩ := q
  obtain ⟨p,a,b⟩ := separate t
  by_cases r : B y x ∈ Submodule.span F {B x x}
  · have c : p (B y x) = 0 := by
      obtain ⟨w,z⟩ := Submodule.mem_span_singleton.mp r
      rw [← z,map_smul,a,smul_zero]
    by_cases s : B x y ∈ Submodule.span F {B y y}
    · have l : B x y = 0 := by
        obtain ⟨w,z⟩ := Submodule.mem_span_singleton.mp s
        have d := congrArg p z
        rw [map_smul,b,smul_eq_mul,mul_one,h x y,c] at d
        simpa [d] using z.symm
      have g : B (x+y) (x+y) = B x x + B y y := by
        simp only [map_add,LinearMap.add_apply,h y x,l,add_zero,zero_add]
      have k : p (B (x+y) (x+y)) = 1 := by rw [g,map_add,a,b,zero_add]
      have m : B x (x+y) = B x x := by rw [map_add,l,add_zero]
      refine ⟨_,K.add_mem i j,x,i,fun o => ?_,fun o => ?_⟩
      · rw [o,map_zero] at k
        exact zero_ne_one k
      obtain ⟨w,z⟩ := Submodule.mem_span_singleton.mp o
      have d := congrArg p z
      rw [map_smul,k,smul_eq_mul,mul_one,m,a] at d
      exact n (by rw [← m,← z,d,zero_smul])
    exact ⟨y,j,x,i,fun e => one_ne_zero (by rw [← b,e,map_zero]),s⟩
  exact ⟨x,i,y,j,n,r⟩

def quad (L : V →ₗ[F] Y) (B : V →ₗ[F] V →ₗ[F] Y) (x : V) := L x + B x x

def shift (L : V →ₗ[F] Y) (B : V →ₗ[F] V →ₗ[F] Y) (x v : V) := L v + B x v + B v x

theorem expand (L : V →ₗ[F] Y) (B : V →ₗ[F] V →ₗ[F] Y) (x v : V) (t : F) :
    quad L B (x + t • v) = quad L B x + t • shift L B x v + t^2 • B v v := by
  simp only [quad,shift,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_add,pow_two,mul_smul]
  abel

theorem Two.four (q : Two K B) (h : ∀ a b, B a b = B b a)
    (L : V →ₗ[F] Y) (x : V) {A : Finset Y} (i : ∀ d ∈ K, quad L B (x+d) ∈ A) :
    4 ≤ #A := by
  obtain ⟨v,j,u,l,n,t⟩ := q.mixed h
  obtain ⟨p,a,b⟩ := separate t
  have z (r s : F) : quad L B (x+r • u) +
      s • shift L B (x+r • u) v + s^2 • B v v ∈ A := by
    rw [← expand,add_assoc]
    exact i _ (K.add_mem (K.smul_mem r l) (K.smul_mem s j))
  have g (r : F) : p (shift L B (x+r • u) v) = p (shift L B x v) - r := by
    simp only [shift,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      h v u,b,smul_eq_mul,mul_one]
    rw [sub_eq_add_neg,show -r = r+r from (by decide : ∀ t : F, -t = t+t) _]
    abel
  let r := p (shift L B x v)
  apply parallel (z r) (z (r-1)) a n
  · rw [g,show p (shift L B x v) = r from rfl,sub_self]
  rw [g,show p (shift L B x v) = r from rfl,sub_sub_cancel]
  exact one_ne_zero

end Mettapedia.Combinatorics.WitnessRigidity.Plane
