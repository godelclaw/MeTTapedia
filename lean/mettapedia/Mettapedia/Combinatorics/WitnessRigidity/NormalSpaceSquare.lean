import Mettapedia.Combinatorics.WitnessRigidity.NormalSpaceSupport

/-!
# Each vertical square belongs to one of two spans
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.NormalSpace
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I}

def RSpace (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y) (c : Word I) :=
  Submodule.span F (Set.range (A L B c))

def VSpace (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y) (c : Word I) :=
  Submodule.span F (Set.range (D L B c))

def E (B : Word I →ₗ[F] Word I →ₗ[F] Y) (i j : I) := crossTerm B (upright i) (upright j)

theorem swap (B : Word I →ₗ[F] Word I →ₗ[F] Y) (i j : I) : E B i j = E B j i := add_comm _ _

theorem rmem (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y) (c : Word I) (i : I) :
    A L B c i ∈ RSpace L B c := Submodule.subset_span (Set.mem_range_self i)

theorem vmem (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y) (c : Word I) (i : I) :
    D L B c i ∈ VSpace L B c := Submodule.subset_span (Set.mem_range_self i)

theorem rle (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y) (c : Word I) :
    RSpace L B c ≤ (jacobian L B c).range := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨ray c i,rfl⟩

theorem vle (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y) (c : Word I) :
    VSpace L B c ≤ (jacobian L B c).range := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨upright i,rfl⟩

variable [Fintype I]

theorem square (p : Test d L B) (s : signs c) (i : I) :
    E B i i ∈ RSpace L B c ∨ E B i i ∈ VSpace L B c := by
  by_contra! h
  obtain ⟨μ,m,a⟩ := Submodule.exists_le_ker_of_notMem h.1
  obtain ⟨ν,n,b⟩ := Submodule.exists_le_ker_of_notMem h.2
  have z : (unit i : I → F) i ≠ 0 := by simp [unit]
  have r : marked B μ ν (unit i) i := by
    unfold marked polar
    rw [up_unit]
    exact ⟨m,n⟩
  obtain ⟨t,v,w⟩ := (detect _ z (μ (change L B c (unit i) i))).mp r
  apply w
  have q := local_law p s (μ := μ) (ν := ν) (fun j => a (rmem L B c j))
    (fun j => b (vmem L B c j)) (unit i) {i} (by intro k e; simp only [mem_singleton] at e; simp [unit,e]) v
  rwa [sum_singleton] at q

theorem diagonal (p : Test d L B) (s : signs c) (i : I) :
    E B i i ∈ (jacobian L B c).range :=
  (square p s i).elim (fun h => rle L B c h) (fun h => vle L B c h)

end Mettapedia.Combinatorics.WitnessRigidity.NormalSpace
