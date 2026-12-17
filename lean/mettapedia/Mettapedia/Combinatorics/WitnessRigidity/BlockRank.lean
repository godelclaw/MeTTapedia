import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mettapedia.Combinatorics.WitnessRigidity.BlockTradeoff

/-!
# Affine dimension of the control observations

The row-pair argument works over every field. Restrict a
finite-dimensional space to the kernel of the difference
between the last two evaluations. The earlier observations
and constants survive. The last observation does not.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

open Diagram

variable {T U : BlockTree} {D E : Diagram} {a b : Bool}
variable {X : Type*} {p : X → D.Out} {q : X → E.Out}
  {W U' : Set X} {A B C : Set (X → Bool)}
  {i : D.Live} {j : E.Live}
variable {K : Type*} [Field K] {n : ℕ}

theorem Probes.rank (h : Probes A W n) (ne : W.Nonempty)
    {V : Submodule K (W → K)} [Module.Finite K V]
    (one : (fun _ => (1:K)) ∈ V)
    (read : ∀ f ∈ A, (fun x : W => if f x then (1:K) else 0) ∈ V) :
    n + 1 ≤ Module.finrank K V := by
  induction h with
  | start =>
    apply Submodule.one_le_finrank_iff.mpr
    intro b
    rw [b,Submodule.mem_bot] at one
    exact one_ne_zero (congrFun one ⟨ne.choose,ne.choose_spec⟩)
  | @next A W n x y g l r m d _ ih =>
    let f : (W → K) →ₗ[K] K := LinearMap.proj ⟨x,l⟩ - LinearMap.proj ⟨y,r⟩
    let H := V ⊓ f.ker
    have eq (z : W → K) : z ∈ f.ker ↔ z ⟨x,l⟩ = z ⟨y,r⟩ :=
      LinearMap.mem_ker.trans sub_eq_zero
    have sm : H < V := by
      refine lt_of_le_not_ge inf_le_left (fun le => ?_)
      have same := (eq _).mp (Submodule.mem_inf.mp (le (read g m))).2
      cases a : g x <;> cases b : g y <;> simp_all
    have : Module.Finite K H := Submodule.finiteDimensional_of_le sm.le
    have prev := ih ne (V := H) (Submodule.mem_inf.mpr ⟨one,(eq _).mpr rfl⟩)
      (fun z k => Submodule.mem_inf.mpr ⟨read z k.1,(eq _).mpr (by simp [k.2])⟩)
    exact Nat.succ_le_of_lt (prev.trans_lt (Submodule.finrank_lt_finrank_of_lt sm))

theorem Controls.rank (h : Controls D T p A) (all : ∀ z, Shows D p W z)
    {V : Submodule K (W → K)} [Module.Finite K V]
    (one : (fun _ => (1:K)) ∈ V)
    (read : ∀ f ∈ A, (fun x : W => if f x then (1:K) else 0) ∈ V) :
    T.size + T.extra + 1 ≤ Module.finrank K V := by
  obtain ⟨x,m,_⟩ := all (.inl true)
  exact (h.full all).rank ⟨x,m⟩ one read

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
