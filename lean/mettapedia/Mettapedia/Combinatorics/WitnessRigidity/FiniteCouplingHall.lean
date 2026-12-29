import Mathlib.Combinatorics.Hall.Finite
import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingRectangle

/-!
# A permutation realizing stochastic domination of two finite observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset Real Concentration ReadProduct
open scoped Classical BigOperators

noncomputable section


variable {X Y : Type*} [Fintype X] [Nonempty X] [Preorder Y]

/-- Every monotone observer of the demand can be answered from at least
as many supplies. The two observations need only share a finite sample
space. Their values may lie in an infinite preorder. -/
def Dominated (d s : X → Y) :=
  ∀ Q : Y → Prop, (∀ a b, a ≤ b → Q a → Q b) →
    prob (fun x => Q (d x)) ≤ prob (fun x => Q (s x))

theorem dominated_iff (d s : X → Y) :
    Dominated d s ↔ ∃ σ : Equiv.Perm X, ∀ x, d x ≤ s (σ x) := by
  let T (x : X) := univ.filter (fun y => d x ≤ s y)
  constructor
  · intro h
    have hh (A : Finset X) : A.card ≤ (A.biUnion T).card := by
      let Q (z : Y) := ∃ x ∈ A, d x ≤ z
      have hm : ∀ a b, a ≤ b → Q a → Q b := by
        rintro a b hab ⟨x,hx,he⟩
        exact ⟨x,hx,he.trans hab⟩
      have hl := prob_le.mp (h Q hm)
      refine (card_le_card ?_).trans (hl.trans (card_le_card ?_))
      · intro x hx
        simp only [mem_filter,mem_univ,true_and]
        exact ⟨x,hx,le_rfl⟩
      intro y hy
      simp only [mem_filter,mem_univ,true_and] at hy
      obtain ⟨x,hx,he⟩ := hy
      exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,he⟩⟩
    obtain ⟨f,hf,ht⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hh
    exact ⟨Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩,
      fun x => (mem_filter.mp (ht x)).2⟩
  rintro ⟨σ,hσ⟩ Q hm
  rw [prob_le]
  apply card_le_card_of_injOn σ _ σ.injective.injOn
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,hm _ _ (hσ x) (mem_filter.mp hx).2⟩

variable {I : Type*} [Fintype I]

def demand (P : X → Prop) (R : I → I → Prop) (x : I → X) :=
  univ.filter (fun j => ∃ i, P (x i) ∧ R i j)

def supply (P : X → Prop) (x : I → X) := univ.filter (fun i => ¬ P (x i))

theorem matches_iff (P : X → Prop) (R : I → I → Prop) :
    Matches P R ↔ Dominated (demand P R) (supply P) := by
  rw [dominated_iff]
  constructor
  · rintro ⟨σ,h⟩
    refine ⟨σ,fun x j hj => ?_⟩
    obtain ⟨i,hi,hr⟩ := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,h x i j hr hi⟩
  rintro ⟨σ,h⟩
  refine ⟨σ,fun x i j hr hi => ?_⟩
  exact (mem_filter.mp (h x (show j ∈ demand P R x from
    mem_filter.mpr ⟨mem_univ _,i,hi,hr⟩))).2

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
