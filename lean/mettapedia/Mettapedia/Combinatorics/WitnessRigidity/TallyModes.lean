import Mettapedia.Combinatorics.WitnessRigidity.TallyHalf
import Mettapedia.Combinatorics.WitnessRigidity.TallyHidden

/-!
# Three site contributions to an ordered pair count

At a single site use one linear axis. At a double site use the union
of the two axes. A square site uses one linear axis and, when its
coefficient is zero, a second axis hidden by the derivative.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Tally
open Finset Module Cross Cross.Ternary
variable {I Y T : Type*} [AddCommGroup Y] [Module F Y] [Fintype I] [Fintype T]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y} {c : Word I}

inductive Mode where
  | single
  | square
  | double
  deriving DecidableEq

def rate : Mode → ℕ
  | .single => 3
  | .square => 4
  | .double => 5

abbrev ChoiceAt (m : Mode) :=
  {z : F × F // z.2 = 0 ∨ (m = .double ∧ z.1 = 0)}

def available (m : Mode) (z : ChoiceAt m) : Prop := m = .square ∧ z.val.1 = 0

instance (m : Mode) (z : ChoiceAt m) : Decidable (available m z) := by
  unfold available
  infer_instance

theorem local_sum (m : Mode) :
    ∑ z : ChoiceAt m, (if available m z then 2 else 1) = rate m := by
  cases m <;> decide

abbrev Rows (m : I → Mode) := ∀ i, ChoiceAt (m i)
abbrev Free (m : I → Mode) (z : Rows m) := {i : I // available (m i) (z i)}
abbrev Squares (m : I → Mode) := {i : I // m i = .square}

variable [DecidableEq I]

theorem total (m : I → Mode) :
    (∑ z : Rows m, 2 ^ Fintype.card (Free m z)) = ∏ i, rate (m i) := by
  simp_rw [← local_sum]
  rw [Fintype.prod_sum (fun i (z : ChoiceAt (m i)) => if available _ z then 2 else 1)]
  apply sum_congr rfl
  intro z _
  rw [prod_ite]
  simp [Free,Fintype.card_subtype]

def base (c : Word I) (b : I → Bool) (m : I → Mode) (z : Rows m) :=
  step c b (fun i => (z i).val.1) (fun i => (z i).val.2)

def spare (c : Word I) (b : I → Bool) (i : I) := dir c (!(b i)) i

def extra (c : Word I) (b : I → Bool) (m : I → Mode) (z : Rows m) (i : Free m z) :=
  spare c b i.val

theorem add_free (c : Word I) (b : I → Bool) (m : I → Mode) (z : Rows m) (x : Free m z → F) :
    base c b m z + shift (extra c b m z) x =
      step c b (fun i => (z i).val.1)
        (fun i => (z i).val.2 + if h : available _ (z i) then x ⟨i,h⟩ else 0) := by
  have t : shift (extra c b m z) x =
      ∑ i, (if h : available _ (z i) then x ⟨i,h⟩ else 0) • spare c b i := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => available (m i) (z i))]
    symm
    conv_rhs => rw [← add_zero (shift _ _)]
    congr 1
    · exact sum_congr rfl fun i _ => by simp only [i.property,↓reduceDIte,extra]
    · exact sum_eq_zero fun i _ => by simp only [i.property,↓reduceDIte,zero_smul]
  rw [t]
  simp only [base,step,spare,add_smul,← add_assoc,sum_add_distrib]

theorem legal_rows (g : signs c) (b : I → Bool) (m : I → Mode)
    (z : Rows m) (x : Free m z → F) :
    legal (c+(base c b m z + shift (extra c b m z) x)) ∧
    legal (c-(base c b m z + shift (extra c b m z) x)) := by
  rw [add_free]
  apply ends g
  intro i
  by_cases a : (z i).val.1 = 0
  · exact .inl a
  right
  have no : ¬available _ (z i) := fun h => a h.2
  simp [no,(z i).property.resolve_right (fun k => a k.2)]

end Mettapedia.Combinatorics.WitnessRigidity.Tally
