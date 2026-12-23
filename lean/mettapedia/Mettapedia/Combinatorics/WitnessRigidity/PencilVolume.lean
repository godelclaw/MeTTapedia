import Mettapedia.Combinatorics.WitnessRigidity.OrbitEnergy
import Mettapedia.Combinatorics.WitnessRigidity.CrossJacobian

/-!
# Bounding collisions by their coordinate projections
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Pencil
open scoped Classical
open Finset Module
variable {I S V Y : Type*} [Fintype I] [DecidableEq I] [Fintype S] [Fintype V] [AddCommGroup V]

omit [Fintype V] in
theorem compare {X Z : Type*} [Fintype Z] (A : Finset X) (p : X → Z) (f : X → V)
    (R : Z → Finset V)
    (inj : ∀ a ∈ A, ∀ b ∈ A, p a = p b → f a = f b → a = b)
    (move : ∀ a ∈ A, ∀ b ∈ A, p a = p b → f a - f b ∈ R (p a)) :
    #A ≤ ∑ z, #(R z) := by
  have t : #A = ∑ z, #(A.filter fun a => p a = z) :=
    card_eq_sum_card_fiberwise (f := p) (fun _ _ => mem_univ _)
  rw [t]
  apply sum_le_sum
  intro z _
  by_cases e : (A.filter fun a => p a = z).Nonempty
  · obtain ⟨b,hb⟩ := e
    obtain ⟨mb,eb⟩ := mem_filter.mp hb
    refine card_le_card_of_injOn (fun a => f a - f b) ?_ ?_
    · intro a ha
      obtain ⟨ma,ea⟩ := mem_filter.mp ha
      rw [← ea]
      exact move a ma b mb (ea.trans eb.symm)
    intro a ha c hc g
    obtain ⟨ma,ea⟩ := mem_filter.mp ha
    obtain ⟨mc,ec⟩ := mem_filter.mp hc
    exact inj a ma c mc (ea.trans ec.symm) (sub_left_inj.mp g)
  rw [not_nonempty_iff_eq_empty.mp e,card_empty]
  exact Nat.zero_le _

def box (s : I → Finset S) := univ.filter (fun t : I → S => ∀ i, t i ∈ s i)

theorem inside {s : I → Finset S} {x : I → S} (h : ∀ i, x i ∈ s i) : x ∈ box s :=
  mem_filter.mpr ⟨mem_univ _,h⟩

theorem volume (s : I → Finset S) : #(box s) = ∏ i, #(s i) := by
  have z (i : I) : #(s i) = ∑ a : S, if a ∈ s i then 1 else 0 := by
    conv_rhs => rw [sum_boole]
    simp
  simp_rw [z]
  rw [Fintype.prod_sum,box,card_filter]
  exact sum_congr rfl fun _ _ => (Fintype.prod_boole).symm

omit [AddCommGroup V] in
theorem limits (R : (I → V) → I → Finset S) (cost : I → V → ℕ)
    (small : ∀ d i, #(R d i) ≤ cost i (d i)) :
    ∑ d : I → V, #(box (R d)) ≤ ∏ i, ∑ v, cost i v := by
  simp_rw [volume]
  rw [Fintype.prod_sum]
  apply sum_le_sum
  intro d _
  gcongr with i _
  exact small d i

end Mettapedia.Combinatorics.WitnessRigidity.Pencil
