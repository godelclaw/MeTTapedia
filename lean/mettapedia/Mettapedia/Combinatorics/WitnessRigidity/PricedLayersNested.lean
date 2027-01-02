import Mettapedia.Combinatorics.WitnessRigidity.PricedLayersBalance

/-!
# Nested threshold tests and a tight test that vanishes early
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Priced.Layers
open Finset
open scoped Classical

noncomputable section

variable {W X P : Type*} [Preorder P]
variable {S : Finset W}

theorem nested {U : Finset W} (h : U ⊆ S) (L : List (Finset W)) :
    hits L U ≤ hits L S ∧ excess L U ≤ excess L S := by
  induction L with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons T L ih =>
    have he : U ∩ T ⊆ S ∩ T := inter_subset_inter h (Subset.refl _)
    have hh : (if (U ∩ T).Nonempty then 1 else 0) ≤ (if (S ∩ T).Nonempty then 1 else 0) := by
      by_cases hw : (U ∩ T).Nonempty
      · simp [hw,hw.mono he]
      simp [hw]
    exact ⟨Nat.add_le_add hh ih.1,Nat.add_le_add (Nat.sub_le_sub_right (card_le_card he) 1) ih.2⟩

namespace Square

abbrev Row := Bool × Bool

def R (y : Row) : Option Bool → Prop
  | none => y.1 = false
  | some c => y.2 = c

def p (_ : Row) (_ : Option Bool) : ℕ := 0

def row (a : Bool) : Finset Row := {(a,false),(a,true)}

def plan := [row false,row true]

theorem valid (a : Bool) : Private R p (row a) := by
  intro y hy
  obtain ⟨b,hb⟩ := y
  have he : b = a := by simp [row] at hy; grind
  refine ⟨some hb,rfl,?_⟩
  rintro ⟨c,d⟩ hcd hr _
  have : d = hb := hr
  simp [row] at hcd
  grind

theorem drops :
    (∀ T ∈ plan, T ⊆ univ ∧ Private R p T) ∧
    plan.Pairwise (fun i j => Covers R p j i) ∧
    (∀ y, uses plan y = 1) ∧ (∀ x, (test R p univ x 0).card = 2) ∧
    hits plan (test R p univ none 0) = 1 ∧ excess plan (test R p univ none 0) = 1 := by
  have h : Covers R p (row true) (row false) := by
    rintro ⟨a,b⟩ _ (_|c) hx
    · exact ⟨(false,false),by simp [row],rfl,le_rfl⟩
    exact ⟨(false,c),by cases c <;> simp [row],rfl,le_rfl⟩
  refine ⟨?_,by simpa [plan] using h,?_,?_,?_,?_⟩
  · simp [plan,valid]
  · rintro ⟨_|_,_|_⟩ <;> simp [plan,row,uses,piece]
  · rintro (_|(_|_)) <;> simp [test,R,p,filter_insert,filter_singleton,show (univ : Finset Row) = row false ∪ row true
      by ext ⟨a,b⟩; cases a <;> cases b <;> simp [row],row]
  all_goals
    have hu : test R p univ none 0 = row false := by
      ext ⟨a,b⟩; cases a <;> cases b <;> simp [mem_test,R,row,p]
    rw [hu]
    have hj (de : DecidableEq Row) : letI := de; row false ∩ row true = ∅ := by
      ext ⟨a,b⟩; cases a <;> cases b <;> simp [row]
    simp only [plan,excess,hits,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    have hi (de : DecidableEq Row) : letI := de; row false ∩ row false = row false := by
      ext; simp
    rw [hj,hi]
    simp [row]

end Square

end

end Mettapedia.Combinatorics.WitnessRigidity.Priced.Layers
