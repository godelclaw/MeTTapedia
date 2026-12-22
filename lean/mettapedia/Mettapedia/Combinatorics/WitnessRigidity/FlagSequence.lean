import Mettapedia.Combinatorics.WitnessRigidity.FlagStep

/-!
# Sequences of observations

Each reading can be an arbitrary function of the linear coordinates
revealed so far. The hypotheses constrain only its variation when an
input direction first becomes visible.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Flag
open Finset Module
open scoped Classical

open Peirce
variable {V Y Z : Type*} [AddCommGroup V] [Module F V] [Fintype V]
  {S T K : Submodule F V} {f : V → Y} {g : V → Z}

def tail (l : ℕ → V →ₗ[F] F) : ℕ → Submodule F V
  | 0 => ⊤
  | n+1 => tail l n ⊓ (l n).ker

def take (u : ℕ → V → Y) (n : ℕ) (x : V) := fun i : Fin n => u i x

variable {l : ℕ → V →ₗ[F] F} {u : ℕ → V → Y} {n : ℕ}

omit [Fintype V] in
theorem in_tail {x : V} : x ∈ tail l n ↔ ∀ i < n, l i x = 0 := by
  induction n with
  | zero => simp [tail]
  | succ n ih =>
    rw [tail,Submodule.mem_inf,ih,LinearMap.mem_ker, Nat.forall_lt_succ_right]

omit [Fintype V] [AddCommGroup V] [Module F V] in
theorem more (u : ℕ → V → Y) (n : ℕ) : Refines (take u (n+1)) (take u n) := by
  intro x y t
  exact funext fun i => congrFun t i.castSucc

omit [Fintype V] [AddCommGroup V] [Module F V] in
theorem last (u : ℕ → V → Y) (n : ℕ) : Refines (take u (n+1)) (u n) :=
  fun _ _ t => congrFun t (Fin.last n)

omit [Fintype V] in
theorem Gain.refine {d : V} (t : Gain f d) (h : Refines g f) : Gain g d := by
  have z (x : V) : #(line f x d) ≤ #(line g x d) := by
    let a (c : F) := x + c • d
    have r : Refines (g ∘ a) (f ∘ a) := fun _ _ v => h _ _ v
    simpa [Peirce.points,line,Function.comp_def,a] using r.mono (⊤ : Submodule F F)
  rcases t with p|⟨b,p⟩
  · exact Or.inl (fun x => (p x).trans (z x))
  exact Or.inr ⟨b,fun x i => (p x i).trans (z x)⟩

def Ordered (l : ℕ → V →ₗ[F] F) (u : ℕ → V → Y) (n : ℕ) : Prop :=
  ∀ i < n, Blind (tail l (i+1)) (u i) ∧ ∀ d ∈ tail l i, l i d ≠ 0 → Gain (u i) d

omit [Fintype V] in
theorem Ordered.blind (a : Ordered l u n) : Blind (tail l n) (take u n) := by
  intro x d p
  apply funext
  intro i
  exact (a i i.isLt).1 x d (in_tail.mpr fun j h =>
    in_tail.mp p j (lt_of_lt_of_le h i.isLt))

theorem Ordered.wide (a : Ordered l u n) : Wide (tail l n) (take u n) := by
  induction n with
  | zero => exact start _
  | succ n ih =>
    have b : Ordered l u n := fun i p => a i (Nat.lt_succ_of_lt p)
    exact (ih b).step b.blind (more u n) (l n) (fun d i j =>
      ((a n n.lt_succ_self).2 d i j).refine (last u n))

theorem Ordered.bound (a : Ordered l u n) (p : tail l n = ⊥)
    (r : Refines g (take u n)) :
    2 ^ finrank F V ≤ #(univ.image g) := by
  have t := (a.wide ⊤).trans (r.mono ⊤)
  unfold visible at t
  rw [p,inf_eq_right.mpr (bot_le : (⊥ : Submodule F V) ≤ ⊤)] at t
  simpa [Peirce.points] using t

end Mettapedia.Combinatorics.WitnessRigidity.Flag
