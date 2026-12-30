import Mettapedia.Combinatorics.WitnessRigidity.TriggerAgreement

/-!
# Neutralization recovers every minimal prohibition
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
open Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E F : Finset I} {i j : I}
variable {x y : Pair I} {X Y : Finset (Pair I)} {a b : Option Bool}
variable {Γ Δ : Finset I → Prop} {σ τ : Finset I → Bool} {b₁ b₂ : Bool}

def clearSet (T : Finset I) (x : Pair I) : Pair I :=
  fun i => if i ∈ T then none else x i

omit [Fintype I] in
theorem Closed.clear (h : Closed X) (hx : x ∈ X) (T : Finset I) : clearSet T x ∈ X := by
  induction T using Finset.induction_on with
  | empty => simpa [clearSet]
  | @insert i T _ ih =>
    have he : clearSet (insert i T) x = put i none (clearSet T x) := by
      funext j
      by_cases hj : j = i
      · simp [clearSet,hj]
      simp [put_other hj,clearSet,hj]
    rw [he]
    exact h _ ih _

theorem Closed.pure (h : Closed X) (hx : x ∈ X) (he : ∀ i ∈ E, x i = some b₁) :
    pureWord E b₁ ∈ X := by
  have hh : pureWord E b₁ = clearSet Eᶜ x := by
    funext j
    by_cases hj : j ∈ E
    · simp [pureWord,clearSet,hj,he _ hj]
    simp [pureWord,clearSet,hj]
  rw [hh]
  exact h.clear hx _

theorem pure_cross (T : Finset I) :
    cross (pureWord T true) (pureWord T false) = T ∧
    cross (pureWord T false) (pureWord T true) = ∅ := by
  constructor <;> ext j <;> by_cases hj : j ∈ T <;> simp [mem_cross,pureWord,hj]

def orient (X : Finset (Pair I)) (T : Finset I) := decide (pureWord T true ∉ X)

theorem Safe.forbids (h : Safe Γ X) (hg : Γ T) :
    pureWord T (orient X T) ∉ X := by
  by_cases hu : pureWord T true ∈ X
  · have hh : orient X T = false := by simp [orient,hu]
    rw [hh]
    intro he
    exact h _ hu _ he (pure_cross T).2 (by rwa [(pure_cross T).1])
  simp [orient,hu]

theorem Closed.inside (h : Closed X) (hs : X ⊆ cube S) (hx : Safe Γ X) :
    X ⊆ oriented S Γ (orient X) := by
  intro x hm
  refine mem_filter.mpr ⟨hs hm,?_,?_⟩
  · intro T ht he
    apply hx.forbids he.1.1
    rw [he.2]
    exact h.pure hm fun i hi => mem_active.mp (ht hi)
  intro T ht he
  apply hx.forbids he.1.1
  rw [he.2]
  exact h.pure hm fun i hi => mem_passive.mp (ht hi)

theorem Closed.formed (h : Closed X) (hx : Sharp S Γ X) : Formed S Γ X := by
  have hh := oriented_size S Γ (orient X)
  have he := eq_of_subset_of_card_le (h.inside hx.inside hx.safe) (hh.1.trans_eq hx.size.symm)
  exact ⟨orient X,hh.2.mp (he ▸ hx.size),he⟩

theorem rigid (S : Finset I) : Rigid S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro Γ hn X hx
    exact (closed_of_smaller hx hn ih).formed hx

theorem classify (hn : ¬ Γ ∅) : Sharp S Γ X ↔ Formed S Γ X := by
  refine ⟨rigid S Γ hn X,?_⟩
  rintro ⟨σ,hs,rfl⟩
  exact hs.sharp

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
