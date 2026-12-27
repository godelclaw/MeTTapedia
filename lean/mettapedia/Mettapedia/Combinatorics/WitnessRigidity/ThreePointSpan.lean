import Mettapedia.Combinatorics.WitnessRigidity.ThreePointRepresentation
import Mettapedia.Combinatorics.WitnessRigidity.LinearBudgetTransfer

/-!
# Linear reconstruction is forced even when the observer can use arbitrary deductions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
open Finset JointTest LinearBudget
open scoped Classical

variable {X I : Type*} [Lattice X]
variable {f : X → ℝ} {x y z : X}

noncomputable section

variable [Fintype X] {p q : X → ℝ}
variable {A : I → X → ℝ}
variable [Fintype I]

omit [Lattice X] in
theorem reconstruct (g : X → ℝ)
    (h : ∀ p q, (∀ a, 0 ≤ p a) → (∀ a, 0 ≤ q a) → Recorded A p q →
      mean p g = mean q g) :
    ∃ u : I → ℝ, charge univ u A = g := by
  let G := fun i => Sum.elim (A i) (-A i)
  have he (w : X ⊕ X → ℝ) (f : X → ℝ) :
      mean w (Sum.elim f (-f)) =
        mean (w ∘ Sum.inl) f - mean (w ∘ Sum.inr) f := by
    rw [on_sum]
    simp [mean,mul_neg,sum_neg_distrib,sub_eq_add_neg]
  have hi : Implication G 0 (Sum.elim g (-g)) := by
    intro w hw hh _
    rw [he]
    apply sub_nonpos.mpr
    apply le_of_eq
    apply h _ _ (fun x => hw _) (fun x => hw _)
    intro i
    exact sub_eq_zero.mp ((he w (A i)).symm.trans (hh i))
  obtain ⟨l,u,_,hu⟩ := hi.prices
  refine ⟨u,?_⟩
  funext x
  have ha := hu (.inl x)
  have hb := hu (.inr x)
  simp only [charge,G,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,mul_neg,
    sum_neg_distrib,Pi.zero_apply,mul_zero,zero_add] at ha hb
  exact le_antisymm (neg_le_neg_iff.mp hb) ha

theorem span :
    Exact A ↔ Distributes X ∧ (∀ i, Modular (A i)) ∧
      ∀ g, Modular g → ∃ u : I → ℝ, charge univ u A = g := by
  constructor
  · intro h
    refine ⟨(h.cancels).distributes,h.modular,fun g hg => reconstruct g ?_⟩
    exact fun _ _ hp hq he => (h.same hp hq he _ hg).symm
  rintro ⟨hd,hg,hw⟩
  apply characterize.mpr
  refine ⟨hd,fun p q _ _ => ⟨?_,fun h i => (h _ (hg i)).symm⟩⟩
  intro he g hh
  obtain ⟨u,rfl⟩ := hw g hh
  rw [mean_charge,mean_charge]
  exact sum_congr rfl fun i _ => congrArg (u i * ·) (he i).symm

end

end Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
