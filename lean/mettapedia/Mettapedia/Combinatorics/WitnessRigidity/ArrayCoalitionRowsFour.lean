import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionTable

/-!
# Joining four families while preserving their internal contacts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies
variable {I : Type} {T S : Finset I} {x y z : I} {i j : Four}
variable [Fintype I] {V : Four → Finset (Finset I)} {R : Table I}


def liftRow (i : Four) (T : Finset I) := T.image fun x => (i,x)

def transversal (R : Table I) (p : I × I) :=
  univ.image fun i => (i,R.entry p i)

def assemble (R : Table I) (V : Four → Finset (Finset I)) :=
  (univ.biUnion fun i => (V i).image (liftRow i)) ∪ (univ.image (transversal R))

omit [Fintype I] in
theorem in_lift : (j,x) ∈ liftRow i T ↔ i = j ∧ x ∈ T := by
  simp [liftRow,and_comm]

omit [Fintype I] in
theorem lift_inj (i : Four) : Function.Injective (liftRow (I := I) i) := by
  intro T U h
  ext x
  have he : (i,x) ∈ liftRow i T ↔ (i,x) ∈ liftRow i U := by rw [h]
  simpa only [in_lift,true_and] using he

omit [Fintype I] in
theorem in_transversal {p : I × I} :
    (i,x) ∈ transversal R p ↔ R.entry p i = x := by
  simp [transversal]

theorem in_assembly {U : Finset (Four × I)} :
    U ∈ assemble R V ↔ (∃ i T, T ∈ V i ∧ liftRow i T = U) ∨ ∃ p, transversal R p = U := by
  simp [assemble]

theorem assembly_size (R : Table I) (h : ∀ i T, T ∈ V i → T.card = 4) :
    ∀ U ∈ assemble R V, U.card = 4 := by
  intro U hu
  rcases in_assembly.mp hu with ⟨i,T,ht,rfl⟩|⟨p,rfl⟩
  · rw [liftRow,card_image_of_injective _ (fun _ _ he => (Prod.mk.inj he).2),h i T ht]
  rw [transversal,card_image_of_injective _ (fun _ _ he => (Prod.mk.inj he).1),
    card_univ,Fintype.card_fin]

theorem inside {U : Finset (Four × I)} (hu : U ∈ assemble R V)
    (hx : (i,x) ∈ U) (hy : (i,y) ∈ U) (hne : x ≠ y) :
    ∃ T ∈ V i, liftRow i T = U := by
  rcases in_assembly.mp hu with ⟨j,T,ht,rfl⟩|⟨p,rfl⟩
  · obtain ⟨rfl,_⟩ := in_lift.mp hx
    exact ⟨T,ht,rfl⟩
  exact False.elim (hne ((in_transversal.mp hx).symm.trans (in_transversal.mp hy)))

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
