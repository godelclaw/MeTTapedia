import Mettapedia.Combinatorics.WitnessRigidity.ChordProjected

/-!
# A persistent partner would erase the vertical square
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Chord
open scoped Classical
open Finset Module Cross Cross.Ternary Turn
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ : Form Y} {i j : I} {c : Word I}

variable [Fintype I]

theorem square_ne (p : Test d 0 B) (i : I) :
    crossTerm B (upright i) (upright i) ≠ 0 := by
  intro e
  have z : B (upright i) (upright i) = 0 := no_two e
  have g : legal (0 : Word I) := fun _ => by change ((0,0) : F × F) ≠ _ ∧ ((0,0) : F × F) ≠ _; decide
  have n : ¬legal (upright i) := by
    intro h
    apply (h i).1
    rw [upright,Pi.single_eq_same]
    decide
  exact p.sep _ g _ n (by simp [eval,z])

omit [Fintype I] in
theorem radial_sum (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (c : Word I) (i : I) :
    A L B c i + A L B (rise c i 1) i + A L B (rise c i (-1)) i =
      -crossTerm B (upright i) (upright i) := by
  simp only [rise_A,rise_D,↓reduceIte,one_smul,neg_smul]
  linear_combination (norm := abel) third (A L B c i) + third (crossTerm B (upright i) (upright i))

omit [Fintype I] in
theorem neighbor_sum (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (c : Word I) (n : j ≠ i) :
    A L B c j + A L B (rise c i 1) j + A L B (rise c i (-1)) j = 0 := by
  simp only [rise_A,ite_eq_right n,one_smul,neg_smul]
  linear_combination (norm := abel) third (A L B c j)

theorem no_constant (p : Test d 0 B) (s : signs c) (l : Link (D 0 B c) i j)
    (a : Link (D 0 B (rise c i 1)) i j) (b : Link (D 0 B (rise c i (-1))) i j) : False := by
  have e := radial_sum 0 B c i
  rw [(p.pattern s).same l,(p.pattern (rise_signs s i 1)).same a,
    (p.pattern (rise_signs s i (-1))).same b,neighbor_sum _ _ _ l.diff] at e
  exact square_ne p i (neg_eq_zero.mp e.symm)

theorem two_links (p : Test d 0 B) (s : signs c)
    (h : ∀ k, μ (crossTerm B (upright i) (upright k)) = 0)
    (n : μ (D 0 B c i) ≠ 0) (l : Link (D 0 B c) i j)
    (a : Link (D 0 B (rise c i 1)) i j) : False := by
  have stable (t : F) (k : I) : μ (D 0 B (rise c i t) k) = μ (D 0 B c k) := by
    rw [rise_D,map_add,map_smul,h,smul_zero,add_zero]
  obtain ⟨u,nz,r⟩ := l.rel
  obtain ⟨v,_,q⟩ := a.rel
  have e : v = u := by
    apply mul_right_cancel₀ n
    rw [← stable 1 i,← smul_eq_mul,← map_smul,← q,stable,r,map_smul,smul_eq_mul,stable]
  subst v
  apply no_constant p s l a
  refine ⟨l.diff,fun z => n (by rw [← stable (-1) i,z,map_zero]),u,nz,?_⟩
  rw [rise_D,rise_D,r,one_smul,one_smul,smul_add,add_right_inj] at q
  rw [rise_D,rise_D,r,q,smul_add,neg_smul,neg_smul,one_smul,one_smul,smul_neg]

end Mettapedia.Combinatorics.WitnessRigidity.Chord
