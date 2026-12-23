import Mettapedia.Combinatorics.WitnessRigidity.NormalSpaceMixed

/-!
# A subspace contained in every derivative image at minimum rank
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.NormalSpace
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I}

def core (B : Word I →ₗ[F] Word I →ₗ[F] Y) :=
  Submodule.span F {z | ∃ i j, (i = j ∨ E B i i ≠ E B j j) ∧ E B i j = z}

def values (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y) :=
  Submodule.span F (Set.range (eval 0 L B))

theorem square_mem (B : Word I →ₗ[F] Word I →ₗ[F] Y) (i : I) :
    Chord.square B i ∈ core B := by
  have v : E B i i ∈ core B := Submodule.subset_span ⟨i,i,Or.inl rfl,rfl⟩
  rwa [E,diagonal_value,Submodule.neg_mem_iff] at v

omit [DecidableEq I] in
theorem value_mem (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y) (x : Word I) :
    eval 0 L B x ∈ values L B := Submodule.subset_span (Set.mem_range_self x)

omit [DecidableEq I] in
theorem derivative_le (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (x : Word I) : (jacobian L B x).range ≤ values L B := by
  rintro _ ⟨u,rfl⟩
  have e : jacobian L B x u = eval 0 L B (x-u) - eval 0 L B (x+u) := by
    simp only [jacobian,eval,LinearMap.add_apply,LinearMap.flip_apply,map_add,map_sub,
      LinearMap.sub_apply]
    linear_combination (norm := abel) third (L u) + third (B x u) + third (B u x)
  rw [e]
  exact (values L B).sub_mem (value_mem _ _ _) (value_mem _ _ _)

omit [DecidableEq I] in
theorem cover (x : Word I) : ∃ a b, signs a ∧ signs b ∧ a+b = -x := by
  have g : ∀ t : F × F, ∃ a b : F × F, a.1 + a.2 ≠ 0 ∧ b.1 + b.2 ≠ 0 ∧ a+b = -t :=
    by decide
  choose a b h using fun i => g (x i)
  exact ⟨a,b,fun i => (h i).1,fun i => (h i).2.1,funext fun i => (h i).2.2⟩

omit [DecidableEq I] in
theorem value_le {U : Submodule F Y} (h : ∀ c, signs c → (jacobian L B c).range ≤ U) :
    values L B ≤ U := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  obtain ⟨a,b,r,s,t⟩ := cover (-x)
  rw [neg_neg] at t
  have z : eval 0 L B x = -(jacobian L B a x + jacobian L B b x) := by
    have e : B a x + B b x = B x x := by rw [← LinearMap.add_apply,← map_add,t]
    have f : B x a + B x b = B x x := by rw [← map_add,t]
    simp only [eval,jacobian,LinearMap.add_apply,LinearMap.flip_apply]
    linear_combination (norm := abel) third (L x) + third (B x x) + e + f
  rw [z]
  exact U.neg_mem (U.add_mem (h a r ⟨x,rfl⟩) (h b s ⟨x,rfl⟩))

variable [Fintype I]

theorem core_le (p : Test d L B) (s : signs c) : core B ≤ (jacobian L B c).range := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,e,rfl⟩
  rcases e with rfl|e
  · exact diagonal p s _
  exact (mixed p s i j).resolve_right e

theorem sufficient (p : Test d L B) (t : Fintype.card I ≤ finrank F (core B)) :
    values L B = core B := by
  apply le_antisymm
  · apply value_le
    exact fun c s => (Submodule.eq_of_le_of_finrank_le (core_le p s) ((p.cap c s).trans t)).ge
  exact (core_le p (centre_signs (fun _ => 0))).trans (derivative_le _ _ _)

end Mettapedia.Combinatorics.WitnessRigidity.NormalSpace
