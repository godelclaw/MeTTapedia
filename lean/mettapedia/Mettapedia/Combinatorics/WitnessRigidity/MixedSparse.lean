import Mettapedia.Combinatorics.WitnessRigidity.AnisotropicPairs

/-!
# A detector supported on at most one vertical direction

Choose a reading of minimal support subject to separating the desired
vector from a subspace. If this subspace is the line of a column,
a reading supported on just one direction suffices. At minimum rank
such a direction occurs at most twice.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mixed
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord NormalSpace Twins
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I}
  {α β : Form Y} {k l : I}
variable [Fintype I]

def Sparse (v : I → Y) (f : Form Y) : Prop :=
  ∀ ⦃k l⦄, f (v k) ≠ 0 → f (v l) ≠ 0 → k ≠ l → Link v k l

omit [DecidableEq I] [Fintype I] in
theorem Sparse.two {v a : I → Y} {f : Form Y} (h : Sparse v f) (p : Pattern a v)
    (x : f (v k) ≠ 0) (y : f (v l) ≠ 0) (n : k ≠ l)
    (b : f (v i) ≠ 0) : i = k ∨ i = l := by
  by_cases e : i = k
  · exact .inl e
  exact .inr (p.unique (h x b (Ne.symm e)) (h x y n))

theorem sparse (p : Test d L B) (s : signs c) {u : Y}
    (m : u ∉ Submodule.span F {D L B c i}) :
    ∃ f : Form Y, f (D L B c i) = 0 ∧ f u ≠ 0 ∧ Sparse (D L B c) f := by
  obtain ⟨f,v,n,best⟩ := Anisotropic.reduce (D L B c) _ m
  have t : f (D L B c i) = 0 := v (Submodule.mem_span_singleton_self _)
  by_cases ex : ∃ k, f (D L B c k) ≠ 0
  swap
  · exact ⟨f,t,n,fun k _ h => (ex ⟨k,h⟩).elim⟩
  obtain ⟨k,hk⟩ := ex
  obtain ⟨g,b,a⟩ := (probes p s).vertical k (fun e => hk (by rw [e,map_zero]))
  let r := (g (D L B c k))⁻¹ • g
  have z (l : I) (h : f (D L B c l) = 0) : r (D L B c l) = 0 := by
    have q := a l (fun e => read_ne e f hk h)
    simp [r,q]
  have o : r (D L B c k) = 1 := by simp [r,inv_mul_cancel₀ b]
  have y : Submodule.span F {D L B c i} ≤ r.ker :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr (z i t)))
  refine ⟨r,z i t,best r y k o hk z,?_⟩
  have d (l : I) (h : r (D L B c l) ≠ 0) : along (D L B c l) (D L B c k) := by
    by_contra e
    exact h (by simp [r,a l e])
  intro j l x y ne
  exact ⟨ne.symm,fun e => x (by rw [e,map_zero]),(d l y).trans (d j x).symm⟩

end Mettapedia.Combinatorics.WitnessRigidity.Mixed
