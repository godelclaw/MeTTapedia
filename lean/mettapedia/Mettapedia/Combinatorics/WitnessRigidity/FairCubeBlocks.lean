import Mettapedia.Combinatorics.WitnessRigidity.FairCubeTests

/-!
# From singleton balance to exact simultaneous product marginals
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FairCube
open Finset JointTest
open scoped Classical

variable {I : Type*}

noncomputable section

variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {C : Ω → Prop} {X Y : Ω → Vec I}

variable [Fintype I]

theorem row_event (x : Vec I) :
    (∑ y, table p C X Y x y) = mean p (bit fun z => C z ∧ X z = x) := by
  simp only [table,mean]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  by_cases h : C z ∧ X z = x
  · simp [bit,h.1,h.2,mul_ite]
  simp [bit,← and_assoc,h]

theorem col_event (y : Vec I) :
    (∑ x, table p C X Y x y) = mean p (bit fun z => C z ∧ Y z = y) := by
  simpa only [table,and_comm (a := Y _ = _)] using
    (row_event (p := p) (C := C) (X := Y) (Y := X) y)

theorem mass : total (table p C X Y) = mean p (bit C) := by
  simp only [total,row_event,mean]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  by_cases h : C z <;> simp [bit,h,mul_ite]

theorem Tests.uniform (h : Tests p C X Y) (a : Vec I) :
    mean p (bit fun z => C z ∧ X z = a) = mean p (bit C) / (2:ℝ)^Fintype.card I ∧
    mean p (bit fun z => C z ∧ Y z = a) = mean p (bit C) / (2:ℝ)^Fintype.card I := by
  have hf := tests_iff.mp h
  have hr := hf.row a
  have hc := hf.col a
  rw [row_event,mass,size_pow] at hr
  rw [col_event,mass,size_pow] at hc
  exact ⟨hr,hc⟩

theorem Tests.pair (h : Tests p C X Y) (x y : Vec I) :
    mean p (bit fun z => C z ∧ X z = x ∧ Y z = y) =
      weight (table p C X Y) (diff x y) / (2:ℝ)^Fintype.card I := by
  rw [← size_pow]
  exact formula.mp (tests_iff.mp h) x y

theorem mask_event (d : Vec I) :
    weight (table p C X Y) d = mean p (bit fun z => C z ∧ diff (X z) (Y z) = d) := by
  simp only [weight,table,mean]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  have he (x : Vec I) : Y z = diff x d ↔ diff x (Y z) = d :=
    ⟨fun h => by rw [h,cancel],fun h => by rw [← h,cancel]⟩
  have hh (x : Vec I) : (C z ∧ X z = x ∧ Y z = diff x d) ↔
      (C z ∧ diff (X z) (Y z) = d) ∧ X z = x := by rw [he]; grind
  simp only [bit,hh]
  by_cases h : C z ∧ diff (X z) (Y z) = d <;> simp [h,mul_ite]

theorem equivalence :
    Tests p C X Y ↔ ∀ x y, mean p (bit fun z => C z ∧ X z = x ∧ Y z = y) =
      mean p (bit fun z => C z ∧ diff (X z) (Y z) = diff x y) / (2:ℝ)^Fintype.card I := by
  rw [tests_iff,formula]
  simp_rw [mask_event,size_pow]
  rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.FairCube
