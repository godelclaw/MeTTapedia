import Mettapedia.Combinatorics.WitnessRigidity.FairCubeRead

/-!
# One-bit conditional tests are complete for the joint table
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FairCube
open Finset JointTest
open scoped Classical

variable {I : Type*}

noncomputable section

variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {C : Ω → Prop} {X Y : Ω → Vec I}

def Equal (p : Ω → ℝ) (A : Ω → Prop) (x : Ω → Bool) :=
  ∀ b : Bool, mean p (bit fun z => A z ∧ x z = b) = mean p (bit fun z => A z ∧ x z = !b)

def Tests (p : Ω → ℝ) (C : Ω → Prop) (X Y : Ω → Vec I) :=
  ∀ i x y, Equal p (rest C X Y i x y) (fun z => X z i) ∧
    Equal p (rest C X Y i x y) (fun z => Y z i)

theorem Equal.at_iff {A : Ω → Prop} {x : Ω → Bool} (b : Bool) :
    Equal p A x ↔
    mean p (bit fun z => A z ∧ x z = b) = mean p (bit fun z => A z ∧ x z = !b) := by
  refine ⟨fun h => h b,?_⟩
  intro h c
  cases b <;> cases c <;> first | exact h | exact h.symm

omit [Fintype Ω] in
theorem rest_other (C : Ω → Prop) (X Y : Ω → Vec I) (i : I) (x y : Vec I) :
    rest C X Y i x (flip i y) = rest C X Y i x y := by
  ext z
  simp only [rest,agree,twice,or_comm]

theorem tests_iff : Tests p C X Y ↔ Fair (table p C X Y) := by
  apply forall_congr'
  intro i
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  rw [Equal.at_iff (x i),Equal.at_iff (y i),left,right,sub_eq_zero,sub_eq_zero,
    row,row,rest_flip,column,column,rest_other,flip_at,flip_at]

end

end Mettapedia.Combinatorics.WitnessRigidity.FairCube
