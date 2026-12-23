import Mettapedia.Combinatorics.WitnessRigidity.UniversalProbeFlags

/-!
# Affine interpolation with sign centres
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
open scoped Classical
open Finset Cross Cross.Ternary Turn LocalProbe
variable {I Y : Type*} [DecidableEq I] [Fintype I] [AddCommGroup Y] [Module F Y]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {x : Word I} {i j : I}

/-- The sample is contained in no proper affine hyperplane. -/
def spans {T : Type*} (q : T → Word I) :=
  ∀ (a : F) (f : Word I →ₗ[F] F), (∀ t, a + f (q t) = 0) → f = 0

def frame (I : Type*) [DecidableEq I] : Option (I × Bool) → Word I
  | none => anchor (0,1)
  | some u => act u (anchor (0,1))

omit [Fintype I] in
theorem frame_signs (u : Option (I × Bool)) : signs (frame I u) := by
  have h : signs (anchor (0,1) : Word I) := fun _ => by simp [anchor]
  cases u
  · exact h
  exact stays _ h

theorem frame_size (I : Type*) [Fintype I] :
    Fintype.card (Option (I × Bool)) = 2 * Fintype.card I + 1 := by
  simp [mul_comm]

theorem frame_spans (I : Type*) [DecidableEq I] [Fintype I] : spans (frame I) := by
  intro a f p
  have g (i : I) (b : Bool) : f (axis i b) = 0 := by
    have e := p (some (i,b))
    have z := p none
    simp only [frame,act,map_add,map_smul,← add_assoc] at e z
    rw [z,zero_add] at e
    simpa [amount,anchor] using e
  apply LinearMap.ext
  intro w
  have s : w = ∑ j, Detach.slot j ((w j).1 + (w j).2,(w j).1) := by
    funext j
    simp [Detach.slot,Finset.sum_apply,Pi.single_apply]
  rw [s,map_sum,LinearMap.zero_apply]
  apply sum_eq_zero
  intro j _
  have h : f (horizontal j) = 0 := g _ true
  have v : f (upright j) = 0 := g _ false
  simp [Detach.slot_eq,h,v]

omit [DecidableEq I] [Fintype I] in
theorem interpolate {T : Type*} [Nonempty T] {q : T → Word I} (s : spans q)
    {a : Y} {f : Word I →ₗ[F] Y} (p : ∀ t, a + f (q t) = 0) (x : Word I) :
    a + f x = 0 := by
  by_contra v
  obtain ⟨μ,h,_⟩ := Submodule.exists_le_ker_of_notMem
    (show a + f x ∉ (⊥ : Submodule F Y) from v)
  have e := s (μ a) (μ.comp f) (fun t => by simpa using congrArg μ (p t))
  have g (y : Word I) : μ (f y) = 0 := DFunLike.congr_fun e y
  obtain ⟨t⟩ := ‹Nonempty T›
  apply h
  rw [map_add,g,add_zero]
  simpa [g] using congrArg μ (p t)

omit [DecidableEq I] [Fintype I] in
theorem determine {T : Type*} [Nonempty T] {q : T → Word I} (s : spans q)
    {M : Word I →ₗ[F] Y} {C : Word I →ₗ[F] Word I →ₗ[F] Y}
    (p : ∀ t, jacobian L B (q t) = jacobian M C (q t)) (x : Word I) :
    jacobian L B x = jacobian M C x := by
  have e := interpolate (a := L-M) (f := B+B.flip-(C+C.flip)) s (fun t => by
    simp only [LinearMap.sub_apply,LinearMap.add_apply]
    have w := p t
    unfold jacobian at w
    linear_combination (norm := abel) w) x
  simp only [LinearMap.sub_apply,LinearMap.add_apply] at e
  unfold jacobian
  linear_combination (norm := abel) e

end Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
