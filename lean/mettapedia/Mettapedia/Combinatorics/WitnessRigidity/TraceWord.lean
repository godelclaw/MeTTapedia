import Mettapedia.Combinatorics.WitnessRigidity.TraceMap

/-!
# Seven legal letters as a weight of total mass one
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Trace
open scoped Classical
open Finset Module Locus


abbrev Letter := F × F
abbrev Word (I : Type*) := Vec (I ⊕ I)

def pack (I : Type*) : (I → Letter) ≃ Word I where
  toFun w := Sum.elim (fun i => (w i).1) (fun i => (w i).2)
  invFun x i := (x (.inl i),x (.inr i))
  left_inv _ := rfl
  right_inv x := by funext i; cases i <;> rfl

def mark (p : Letter) : F := if p.1 = 0 → p.2 = 0 then 1 else 0

theorem mark_sum : ∑ p, mark p = 1 := by decide

theorem mark_neg (p : Letter) : mark (-p) = mark p := by revert p; decide

variable {I : Type*} [Fintype I]

def mass (w : I → Letter) := ∏ i, mark (w i)

def accept (x : Word I) := mass ((pack I).symm x)

omit [Fintype I] in
theorem pack_neg (w : I → Letter) : pack I (-w) = -pack I w := by
  funext i; cases i <;> rfl

theorem accept_iff (x : Word I) :
    accept x = if (∀ i, x (.inl i) = 0 → x (.inr i) = 0) then 1 else 0 := by
  change (∏ i, if x (.inl i) = 0 → x (.inr i) = 0 then (1:F) else 0) = _
  rw [Fintype.prod_boole]

theorem accept_neg (x : Word I) : accept (-x) = accept x := by
  simp [accept_iff]

variable [DecidableEq I]

def avg (f : Word I → F) := ∑ x, accept x * f x

theorem total : ∑ x : Word I, accept x = 1 := by
  rw [← Equiv.sum_comp (pack I) accept]
  simp only [accept,Equiv.symm_apply_apply,mass]
  rw [← Fintype.prod_sum (fun _ : I => mark)]
  simp [mark_sum]

theorem by_letters (f : Word I → F) :
    avg f = ∑ w, mass w * f (pack I w) := by
  rw [avg,← Equiv.sum_comp (pack I)]
  simp only [accept,Equiv.symm_apply_apply]

theorem reflect (f : Word I → F) : avg (fun x => f (-x)) = avg f := by
  unfold avg
  conv_rhs => rw [← Equiv.sum_comp (Equiv.neg (Word I))]
  simp only [Equiv.neg_apply,accept_neg]

theorem odd_zero {f : Word I → F} (h : ∀ x, f (-x) = -f x) : avg f = 0 := by
  have t := reflect f
  simp_rw [avg,h,mul_neg,sum_neg_distrib] at t
  exact (by decide : ∀ a : F, -a = a → a = 0) _ t

theorem avg_constant (a : F) : avg (fun _ : Word I => a) = a := by
  rw [avg,← sum_mul,total,one_mul]

end Mettapedia.Combinatorics.WitnessRigidity.Trace
