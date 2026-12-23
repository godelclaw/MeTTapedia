import Mettapedia.Combinatorics.WitnessRigidity.UniversalProbeSeparation

/-!
# A spanning criterion for exact identification from values and derivatives
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
open scoped Classical
open Finset Cross Cross.Ternary Turn LocalProbe
variable {I Y : Type*} [DecidableEq I] [Fintype I] [AddCommGroup Y] [Module F Y]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {x : Word I} {i j : I}

variable {T : Type*} {q : T → Word I}

omit [DecidableEq I] [Fintype I] in
theorem spans.nonempty [Nonempty I] (s : spans q) : Nonempty T := by
  obtain ⟨i⟩ := ‹Nonempty I›
  by_contra n
  let f : Word I →ₗ[F] F := {
    toFun := fun x => (x i).2
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have e := s 0 f (fun t => (n ⟨t⟩).elim)
  have g : (1 : F) = 0 := DFunLike.congr_fun e (anchor (0,1))
  exact one_ne_zero g

omit [DecidableEq I] in
theorem transport [Nonempty T] (s : spans q)
    {e : Y} {M : Word I →ₗ[F] Y} {C : Word I →ₗ[F] Word I →ₗ[F] Y}
    (p : Test d L B) (sep : ∀ x, legal x → ∀ y, ¬legal y → eval e M C x ≠ eval e M C y)
    (h : ∀ t, jacobian M C (q t) = jacobian L B (q t)) : Test e M C := by
  refine ⟨sep,fun c v => ?_⟩
  rw [determine s h]
  exact p.cap c v

def certifies (q : T → Word I) :=
  ∀ (d : Output I) (L : Word I →ₗ[F] Output I) (B : Word I →ₗ[F] Word I →ₗ[F] Output I),
    (∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y) →
    (∀ t, eval d L B (q t) = eval (offset I 0) (slope 0 0) (form 0) (q t) ∧
      jacobian L B (q t) = jacobian (slope 0 0) (form 0) (q t)) → Test d L B

theorem criterion [Nonempty I] : certifies q ↔ spans q := by
  constructor
  · intro p a f e
    exact square_iff.mp (p _ _ _ (separates a f) (fun t => hidden (e t)))
  intro s d L B sep h
  have := s.nonempty
  have p : Test (offset I 0) (slope 0 0) (form 0) := square_iff.mpr rfl
  exact transport s p sep (fun t => (h t).2)

theorem minimum [Nonempty I] [Fintype T] (s : certifies q) :
    2 * Fintype.card I + 1 ≤ Fintype.card T := by
  have h := criterion.mp s
  have := h.nonempty
  exact enough h

theorem value_blind (i : I) :
    ∃ (a b : F) (f g : Word I →ₗ[F] F),
      Test (offset I a) (slope a f) (form f) ∧ ¬Test (offset I b) (slope b g) (form g) ∧
      ∀ c, signs c → eval (offset I a) (slope a f) (form f) c =
        eval (offset I b) (slope b g) (form g) c := by
  let g : Word I →ₗ[F] F := {
    toFun := fun c => (c i).1+(c i).2
    map_add' := by intros; simp; ring
    map_smul' := by intros; simp [mul_add] }
  have n : g ≠ 0 := by
    intro e
    have r := DFunLike.congr_fun e (anchor (0,1))
    simp [g,anchor] at r
  refine ⟨1,0,0,g,square_iff.mpr rfl,mt square_iff.mp n,fun c h => ?_⟩
  have t := (by decide : ∀ t : F, t ≠ 0 → t^2 = 1) (g c) (h i)
  simp [value,t]

end Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
