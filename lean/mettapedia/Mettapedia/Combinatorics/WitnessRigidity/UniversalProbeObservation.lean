import Mettapedia.Combinatorics.WitnessRigidity.UniversalProbeComplement

/-!
# Exactly which linear measurements determine the rank condition
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
open scoped Classical
open Finset Cross Cross.Ternary Turn LocalProbe
variable {I Y : Type*} [DecidableEq I] [Fintype I] [AddCommGroup Y] [Module F Y]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {x : Word I} {i j : I}
variable {T : Type*} {k : T → Word I → F}

def observe (k : T → Word I → F) (p : Word I → Y) (t : T) : Y :=
  ∑ x, k t x • p x

/-- Scalar quadratics in the observation kernel must have zero derivative. -/
def sufficient (k : T → Word I → F) :=
  ∀ (a : F) (f : Word I →ₗ[F] F) (C : Word I →ₗ[F] Word I →ₗ[F] F),
    (∀ t, observe k (eval a f C) t = 0) → ∀ x, jacobian f C x = 0

def decides (Y : Type*) [AddCommGroup Y] [Module F Y] (k : T → Word I → F) :=
  ∀ (d e : Y) (L M : Word I →ₗ[F] Y) (B C : Word I →ₗ[F] Word I →ₗ[F] Y),
    Test d L B → (∀ x, legal x → ∀ y, ¬legal y → eval e M C x ≠ eval e M C y) →
    (∀ t, observe k (eval d L B) t = observe k (eval e M C) t) → Test e M C

theorem sufficient.read (s : sufficient k)
    {e : Y} {M : Word I →ₗ[F] Y} {C : Word I →ₗ[F] Word I →ₗ[F] Y}
    (h : ∀ t, observe k (eval d L B) t = observe k (eval e M C) t) (x : Word I) :
    jacobian L B x = jacobian M C x := by
  apply LinearMap.ext
  intro w
  apply sub_eq_zero.mp
  by_contra v
  obtain ⟨μ,n,_⟩ := Submodule.exists_le_ker_of_notMem
    (show jacobian L B x w - jacobian M C x w ∉ (⊥ : Submodule F Y) from v)
  let f := μ.comp (L-M)
  let D := LinearMap.compr₂ (B-C) μ
  have g : ∀ t, observe k (eval (μ (d-e)) f D) t = 0 := by
    intro t
    have r := congrArg μ (h t)
    apply Eq.trans _ (sub_eq_zero.mpr r)
    simp only [observe,map_sum,map_smul,← sum_sub_distrib,← smul_sub]
    apply sum_congr rfl
    intro y _
    congr 1
    simp [eval,f,D]
    abel
  have z := DFunLike.congr_fun (s _ _ _ g x) w
  apply n
  simp [jacobian,f,D] at z ⊢
  linear_combination (norm := abel) z

theorem sufficient.decides_all (s : sufficient k) (Y : Type*) [AddCommGroup Y] [Module F Y] :
    decides Y k := by
  intro d e L M B C p sep h
  refine ⟨sep,fun x u => ?_⟩
  rw [← s.read h x]
  exact p.cap x u

theorem necessity (p : decides (Target I) k) : sufficient k := by
  intro a f C h
  apply complementary_zero (a := a)
  intro t n
  apply p _ _ _ _ _ _ (reference I t n) (fan_sep _ _ _ _)
  intro u
  apply Prod.ext
  · simp [observe,Prod.fst_sum,fan_eval]
  simp only [observe,Prod.snd_sum,Prod.smul_snd,fan_eval]
  change observe k (eval (0 : F) 0 0) u = observe k (eval a f C) u
  rw [h]
  simp [observe,eval]

theorem measurements : decides (Target I) k ↔ sufficient k :=
  ⟨necessity,fun s => s.decides_all _⟩

end Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
