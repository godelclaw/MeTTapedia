import Mettapedia.Combinatorics.WitnessRigidity.TraceWord

/-!
# Integrating one coordinate by swapping two independent copies
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Trace
open scoped Classical
open Finset Module Locus
variable {I : Type*} [Fintype I] [DecidableEq I]

def exchange {A : Type*} (i : I) : Equiv.Perm ((I → A) × A) where
  toFun p := (Function.update p.1 i p.2,p.1 i)
  invFun p := (Function.update p.1 i p.2,p.1 i)
  left_inv p := by simp
  right_inv p := by simp

variable {K A : Type*} [Field K] [Fintype A]

omit [Fintype A] in
theorem exchange_prod (i : I) (w : I → A → K) (x : I → A) (a : A) :
    (∏ j, w j (Function.update x i a j)) * w i (x i) =
    (∏ j, w j (x j)) * w i a := by
  rw [← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul univ (fun j => w j (x j))
    (mem_univ i),Function.update_self]
  have e : (∏ j ∈ univ.erase i, w j (Function.update x i a j)) =
      ∏ j ∈ univ.erase i, w j (x j) := by
    refine prod_congr rfl fun j t => ?_
    rw [Function.update_of_ne (mem_erase.mp t).1]
  rw [e,mul_right_comm]

theorem integrate (w : I → A → K) (i : I) (h : ∑ a, w i a = 1) (f : (I → A) → K) :
    ∑ x, (∏ j, w j (x j)) * f x =
      ∑ x, (∏ j, w j (x j)) * ∑ a, w i a * f (Function.update x i a) := by
  let g (p : (I → A) × A) := ((∏ j, w j (p.1 j)) * w i p.2) * f p.1
  have t := Equiv.sum_comp (exchange i) g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at t
  have eq (x : I → A) : ∑ a, g (x,a) = (∏ j, w j (x j)) * f x := by
    simp only [g,← sum_mul,← mul_sum,h,mul_one]
  have u (x : I → A) (a : A) : g (exchange i (x,a)) =
      (∏ j, w j (x j)) * (w i a * f (Function.update x i a)) := by
    simp only [g,exchange,Equiv.coe_fn_mk]
    rw [exchange_prod,mul_assoc]
  simp_rw [u,← mul_sum,eq] at t
  exact t.symm

def basis (k : I ⊕ I) : Word I := Pi.single k 1

def install (i : I) (c : Word I) (p : Letter) :=
  c + p.1 • basis (.inl i) + p.2 • basis (.inr i)

omit [Fintype I] [DecidableEq I] in
theorem pack_apply (x : I → Letter) :
    pack I x = Sum.elim (fun i => (x i).1) (fun i => (x i).2) := rfl

omit [Fintype I] in
theorem pack_update (i : I) (x : I → Letter) (p : Letter) :
    pack I (Function.update x i p) =
      install i (pack I (Function.update x i 0)) p := by
  funext k
  rcases k with j|j <;> by_cases h : j = i <;>
    simp [pack_apply,install,basis,h]

theorem evaluate (i : I) (f : Word I → F) {v : F}
    (t : ∀ c, c (.inl i) = 0 → c (.inr i) = 0 →
      ∑ p, mark p * f (install i c p) = v) :
    avg f = v := by
  rw [by_letters]
  have e := integrate (fun _ : I => mark) i mark_sum (fun w => f (pack I w))
  change (∑ w, mass w * f (pack I w)) = _ at e
  rw [e]
  have q (x : I → Letter) : ∑ p, mark p * f (pack I (Function.update x i p)) = v := by
    exact (sum_congr rfl fun p _ => congrArg (fun u => mark p * f u) (pack_update i x p)).trans
      (t _ (by simp [pack_apply]) (by simp [pack_apply]))
  simp_rw [q]
  exact (by_letters (fun _ => v)).symm.trans (avg_constant v)

end Mettapedia.Combinatorics.WitnessRigidity.Trace
