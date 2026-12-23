import Mettapedia.Combinatorics.WitnessRigidity.SeedChoiceNand
import Mettapedia.Combinatorics.WitnessRigidity.SeedChoiceFixed

/-!
# Short circuit evaluation with one fresh direction shared across a whole level
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.SeedChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
variable {I W J : Type*} {f : (I → Bool) → Bool} {p : W → Strategy I Bool}
def first (p q : Strategy I Bool) : Strategy I Bool :=
  p.bind (fun b => if b then q.bind (fun c => .stop (!c)) else .stop true)

theorem first_answer (p q : Strategy I Bool) (x : I → Bool) :
    answer (first p q) x = !(answer p x && answer q x) := by
  simp only [first,answer,run_bind]
  cases (run x p).2 <;> simp [run,run_bind]

theorem first_paid (p q : Strategy I Bool) (x : I → Bool) :
    paid (first p q) x = paid p x + if answer p x then paid q x else 0 := by
  rw [paid,first,cost_bind]
  unfold answer paid
  cases (run x p).2 <;> simp [run,run_bind]

def join (p : W → Strategy I Bool) (a : Bool × W) : Strategy (I ⊕ I) Bool :=
  let l := rename Sum.inl (p a.2)
  let r := rename Sum.inr (p a.2)
  if a.1 then first l r else first r l

def Correct (f : (I → Bool) → Bool) (p : W → Strategy I Bool) :=
  ∀ x a, answer (p a) x = f x

theorem join_ok (h : Correct f p) : Correct (nand f f) (join p) := by
  rintro x ⟨b,a⟩
  cases b <;> simp [join,first_answer,answer_rename,h _ _,nand,Bool.and_comm]

variable [Fintype W]

def total (p : W → Strategy I Bool) (x : I → Bool) := ∑ a, paid (p a) x

theorem join_total (h : Correct f p) (x : I ⊕ I → Bool) :
    let l := x ∘ Sum.inl
    let r := x ∘ Sum.inr
    total (join p) x = total p l + total p r + (if f l then total p r else 0) +
      (if f r then total p l else 0) := by
  simp only [total,Fintype.sum_prod_type,Fintype.sum_bool,join,Bool.false_eq_true,
    ite_false,ite_true,first_paid,answer_rename,paid_rename,h _ _]
  cases f (x ∘ Sum.inl) <;> cases f (x ∘ Sum.inr) <;> simp [sum_add_distrib] <;> omega

end Mettapedia.Combinatorics.WitnessRigidity.SeedChoice
