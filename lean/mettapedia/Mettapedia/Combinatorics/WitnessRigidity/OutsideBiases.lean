import Mathlib.Tactic.LinearCombination
import Mettapedia.Combinatorics.WitnessRigidity.PartitionBarrier

/-!
# Exact inference on restriction fibers

Any two distinct biases per outside bit suffice to determine the
indicator. Linear representations of the answers to all these
queries therefore have exactly the same costs in subcubes as
pointwise representations.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {D E : Diagram} {P : D.Out → Prop} {a : Bool} {i j k : ℕ} {K : Type*}
  [Field K] {p q : K} {f g x : D.Out → K} {y : E.Out → K}

def expect (D : Diagram) (x f : D.Out → K) := ∑ w, x w * f w

noncomputable def event (D : Diagram) (x : D.Out → K) (P : D.Out → Prop) :=
  D.expect x (fun w => flag K (P w))

inductive Query (p q : K) : (D : Diagram) → (D.Out → K) → Prop
  | inner (b : Bool) : Query p q (DeMorgan.inner b) (fun _ => 1)
  | outer (b : Bool) (r : K) (h : r = p ∨ r = q) :
      Query p q (DeMorgan.outer b) (fun (w : Bool) => if w then r else 1-r)
  | node {D E : Diagram} (a : Bool) {x : D.Out → K} {y : E.Out → K}
      (l : Query p q D x) (r : Query p q E y) :
      Query p q (DeMorgan.node a D E) (fun w => x w.1 * y w.2)

theorem expect_prod (x : D.Out → K) (y : E.Out → K) (a : Bool)
    (f : (node a D E).Out → K) :
    (node a D E).expect (fun w => x w.1 * y w.2) f =
      D.expect x (fun u => E.expect y (fun v => f (u,v))) := by
  unfold expect
  change (∑ w : D.Out × E.Out, x w.1 * y w.2 * f w) = _
  rw [Fintype.sum_prod_type]
  simp [mul_sum,mul_assoc]

theorem event_prod (x : D.Out → K) (y : E.Out → K) (a : Bool)
    (P : D.Out → Prop) (Q : E.Out → Prop) :
    (node a D E).event (fun w => x w.1 * y w.2) (fun w => P w.1 ∧ Q w.2) =
      D.event x P * E.event y Q := by
  unfold event
  rw [expect_prod]
  simp only [expect,flag_and,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  ring

theorem Query.total (h : Query p q D x) : ∑ w, x w = 1 := by
  induction h with
  | inner b => change (∑ _ : Unit, (1:K)) = 1; simp
  | outer b r _ =>
    change (∑ w : Bool, if w then r else 1-r) = 1
    simp
  | @node D E a x y _ _ ih ik =>
    change (∑ w : D.Out × E.Out, x w.1 * y w.2) = 1
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,ik,mul_one,ih]

theorem outer_injective (ne : p ≠ q) (f g : Bool → K)
    (h : p * f true + (1-p)*f false = p*g true + (1-p)*g false)
    (k : q * f true + (1-q)*f false = q*g true + (1-q)*g false) : f = g := by
  have t : f true = g true := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination (1-q)*h - (1-p)*k
  have s : f false = g false := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination p*k - q*h
  exact funext fun b => by cases b <;> assumption

theorem query_injective (t : Formula D) (ne : p ≠ q)
    (h : ∀ x, Query p q D x → D.expect x f = D.expect x g) : f = g := by
  induction t with
  | inner b =>
    have e := h _ (.inner b)
    change (∑ v : Unit, 1 * f v) = ∑ v : Unit, 1 * g v at e
    rw [Fintype.sum_unique,Fintype.sum_unique,one_mul,one_mul] at e
    exact funext fun v => by cases v; exact e
  | outer b =>
    have e (r) (k : r = p ∨ r = q) :
        r * f true + (1-r)*f false = r*g true + (1-r)*g false := by
      have z := h _ (.outer b r k)
      change (∑ w : Bool, (if w then r else 1-r) * f w) =
        ∑ w : Bool, (if w then r else 1-r) * g w at z
      simpa [add_comm] using z
    exact outer_injective ne _ _ (e p (.inl rfl)) (e q (.inr rfl))
  | @node a D E _ _ ih ik =>
    have hf (y : E.Out → K) (hy : Query p q E y) :
        (fun u => E.expect y (fun v => f (u,v))) =
        (fun u => E.expect y (fun v => g (u,v))) := by
      apply ih
      intro x hx
      rw [← expect_prod x y a f,← expect_prod x y a g]
      exact h _ (.node a hx hy)
    funext w
    have e : (fun v => f (w.1,v)) = (fun v => g (w.1,v)) :=
      ik fun y hy => congrFun (hf y hy) w.1
    exact congrFun e w.2

def Summary (D : Diagram) (p q : K) (f : D.Out → K) (m : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (S : I → D.Out → Prop) (c : I → K), Fintype.card I ≤ m ∧
    (∀ i, D.Basic (S i)) ∧ ∀ x, Query p q D x → D.expect x f = ∑ i, c i * D.event x (S i)

theorem expect_linear {I : Type} [Fintype I] (x : D.Out → K)
    (S : I → D.Out → Prop) (c : I → K) :
    D.expect x (fun w => ∑ i, c i * flag K (S i w)) = ∑ i, c i * D.event x (S i) := by
  simp only [event,expect,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl fun w _ => mul_left_comm ..

theorem summary_iff (t : Formula D) (ne : p ≠ q) :
    D.Summary p q f k ↔ D.Expansion K f k := by
  constructor
  · rintro ⟨I,w,S,c,l,e,h⟩
    refine ⟨I,w,S,c,l,e,congrFun (query_injective t ne ?_)⟩
    intro x hx
    rw [expect_linear,h x hx]
  rintro ⟨I,w,S,c,l,e,h⟩
  refine ⟨I,w,S,c,l,e,fun x _ => ?_⟩
  rw [funext h,expect_linear]

universe u

theorem summary_sharp (s : ℕ) (h : 0 < s) :
    ∃ D, Formula D ∧ D.c = s ∧ D.n = 2*s ∧ D.count univ = 2^s+1 ∧
      ∀ (K : Type u) [Field K] (p q : K), p ≠ q → ∀ m,
        D.Summary p q (fun w => flag K (D.cell (.inl false) w)) m ↔ 2^s-1 ≤ m := by
  obtain ⟨D,t,i,j,n,e⟩ := expansion_sharp.{u} s h
  exact ⟨D,t,i,j,n,fun K _ _ _ ne m => (summary_iff t ne).trans (e K m)⟩

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
