import Mettapedia.Combinatorics.WitnessRigidity.LocalProbeMinor

/-!
# Choosing one minor to witness two active columns
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LocalProbe
open scoped Classical
open Finset Cross Cross.Ternary Turn
variable {I Y : Type*} [DecidableEq I] [Fintype I] [AddCommGroup Y] [Module F Y]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Y →ₗ[F] F} {x : Word I} {i : I}

def active (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y) (i : I) (x : Word I) :=
  D L B x i ≠ 0 ∧ A L B x i ≠ 0

omit [Fintype I] in
theorem detect (s : signs x) (h : minor μ ν L B i x ≠ 0) : active L B i x := by
  have n := mul_ne_zero (s i) h
  rw [← radial_minor] at n
  exact ⟨fun z => n (by simp [z]),fun z => n (by simp [z])⟩

theorem transverse (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y)
    (s : signs x) (h : active L B i x) : A L B x i ∉ Submodule.span F {D L B x i} := by
  intro m
  obtain ⟨t,e⟩ := Submodule.mem_span_singleton.mp m
  have v : t ≠ 0 := fun f => h.2 (by rw [← e,f,zero_smul])
  let J := (jacobian L B x).rangeRestrict
  have z : ∑ j, ((unit i j : F) • radial J x j + ((-t) • (unit i : I → F)) j • vertical J j) = 0 := by
    have g : t • vertical J i = radial J x i := Subtype.ext e
    simp [unit,Pi.single_apply,ite_smul,mul_ite,sum_add_distrib,← g]
  obtain ⟨j,r,w,_⟩ := sound d L B sep x s _ _ z i (by simp [unit]) (by simp [unit,v])
  simp [unit,r] at w

theorem witness (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y)
    (s : signs x) (h : active L B i x) :
    ∃ μ ν, minor μ ν L B i x ≠ 0 := by
  obtain ⟨μ,a,t⟩ := Submodule.exists_le_ker_of_notMem (transverse sep s h)
  obtain ⟨ν,b,_⟩ := Submodule.exists_le_ker_of_notMem
    (show D L B x i ∉ (⊥ : Submodule F Y) from h.1)
  have e : μ (D L B x i) = 0 := t (Submodule.mem_span_singleton_self _)
  refine ⟨μ,ν,fun f => ?_⟩
  have g := radial_minor μ ν L B i x
  rw [e,f,mul_zero,mul_zero,sub_zero] at g
  exact mul_ne_zero a b g

end Mettapedia.Combinatorics.WitnessRigidity.LocalProbe
