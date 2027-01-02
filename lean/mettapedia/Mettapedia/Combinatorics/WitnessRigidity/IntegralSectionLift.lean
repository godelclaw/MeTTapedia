import Mettapedia.Combinatorics.WitnessRigidity.IntegralSectionEquality

/-!
# Extending a prescription on atoms and testing recovery
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
open Finset SignedMarginal
open LocalDistribution (Agrees)
open scoped Classical

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → ℤ}
variable {F : Visible V}

noncomputable section

def lift (f : (V → A) → Law V A) : Operator V A :=
  AddMonoidHom.mk' (fun w => ∑ a, w a • f a) (by
    intro w u
    simp only [Pi.add_apply,add_smul,sum_add_distrib])

theorem lift_apply (f : (V → A) → Law V A) (w : Law V A) :
    lift f w = ∑ a, w a • f a := rfl

theorem lift_atom (f : (V → A) → Law V A) (a : V → A) : lift f (atom a) = f a := by
  rw [lift_apply,sum_eq_single a]
  · simp [atom]
  · intro b _ h
    simp [atom,h]
  · simp

theorem lift_add (f g : (V → A) → Law V A) (w : Law V A) :
    lift (fun a => f a + g a) w = lift f w + lift g w := by
  simp only [lift_apply,smul_add,sum_add_distrib]

theorem observe_sum {I : Type*} (i : Finset I) (f : I → Law V A) (s : Finset V)
    (a : V → A) :
    observe (∑ j ∈ i, f j) s a = ∑ j ∈ i, observe (f j) s a := by
  simp only [observe,Finset.sum_apply]
  exact sum_comm

theorem observe_atom (s : Finset V) (a b : V → A) :
    observe (atom b) s a = if Agrees s b a then 1 else 0 := by
  simp [observe,atom]

theorem recover_lift {f : (V → A) → Law V A} {D : ℤ} (s : Finset V) (a : V → A)
    (h : ∀ b, observe (f b) s a = D * observe (atom b) s a) (w : Law V A) :
    observe (lift f w) s a = D * observe w s a := by
  rw [lift_apply,observe_sum]
  conv => rhs; rw [decomposes w,observe_sum,mul_sum]
  apply sum_congr rfl
  intro b _
  rw [observe_smul,observe_smul,h,mul_left_comm]

theorem unary {u v : Law V A} (h : Realizes F (observe u) v) (i : V)
    (hi : F {i}) (f : A → Law V A) :
    lift (fun a => f (a i)) u = lift (fun a => f (a i)) v := by
  have he (w : Law V A) : lift (fun a => f (a i)) w =
      ∑ c, observe w {i} (fun _ => c) • f c := by
    rw [lift_apply,← sum_fiberwise _ (fun a : V → A => a i) (fun a => w a • f (a i))]
    apply sum_congr rfl
    intro c _
    have eq (a : V → A) : Agrees {i} a (fun _ => c) ↔ a i = c := by simp [Agrees]
    simp only [observe,eq,sum_smul]
    exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]
  rw [he,he]
  simp only [h _ hi]

end

end Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
