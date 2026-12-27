import Mettapedia.Combinatorics.WitnessRigidity.ThreePointObstruction

/-!
# Maximizing a strictly supermodular statistic on a closed set of passing laws
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
open Finset JointTest LinearBudget
open scoped Classical

variable {X I : Type*} [Lattice X]
variable {f : X → ℝ} {x y z : X}

noncomputable section

def Modular (g : X → ℝ) :=
  ∀ x y, g x + g y = g (x ⊓ y) + g (x ⊔ y)

variable [Fintype X] {p q : X → ℝ}

def reward (x : X) := ∑ z : X, bit (fun t => z ≤ t) x

theorem improves (hn : ¬ (x ≤ y ∨ y ≤ x)) : Rises reward x y := by
  unfold Rises reward
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_lt_sum
  · intro z _
    by_cases hx : z ≤ x
    · have h : z ≤ x ⊔ y := hx.trans le_sup_left
      by_cases hy : z ≤ y <;> simp [bit,hx,hy,h]
    · by_cases hy : z ≤ y
      · have h : z ≤ x ⊔ y := hy.trans le_sup_right
        simp [bit,hx,hy,h]
      · simp [bit,hx,hy]
        split <;> norm_num
  · refine ⟨x ⊔ y,mem_univ _,?_⟩
    have hl : ¬ x ⊔ y ≤ x := fun h => hn (.inr (le_sup_right.trans h))
    have hr : ¬ x ⊔ y ≤ y := fun h => hn (.inl (le_sup_left.trans h))
    have hh : ¬ x ⊔ y ≤ x ⊓ y := fun h => hl (h.trans inf_le_left)
    norm_num [bit,hl,hr,hh]

def Same (p q : X → ℝ) :=
  ∀ g, Modular g → mean q g = mean p g

def Allowed (p f : X → ℝ) : Set (X → ℝ) :=
  {q | (∀ z, 0 ≤ q z) ∧ Same p q ∧ mean q f ≤ 0}

omit [Lattice X] in
theorem continuous_mean (g : X → ℝ) : Continuous (fun w => mean w g) :=
  continuous_finsetSum _ fun _ _ => (continuous_apply _).mul continuous_const

theorem allowed_compact (p f : X → ℝ) : IsCompact (Allowed p f) := by
  have he : Allowed p f = (⋂ z, {q | 0 ≤ q z}) ∩
      (⋂ g : {g : X → ℝ // Modular g}, {q | mean q g.val = mean p g.val}) ∩
      {q | mean q f ≤ 0} := by
    ext q
    simp [Allowed,Same,and_assoc]
  apply (isCompact_Icc (a := 0) (b := fun _ => ∑ x, p x)).of_isClosed_subset
  · rw [he]
    exact ((isClosed_iInter fun z => isClosed_le continuous_const (continuous_apply z)).inter
      (isClosed_iInter fun g => isClosed_eq (continuous_mean _) continuous_const)).inter
      (isClosed_le (continuous_mean _) continuous_const)
  · intro q h
    have ht : ∑ x, q x = ∑ x, p x := by
      simpa [mean] using h.2.1 (fun _ => 1) (fun _ _ => rfl)
    exact ⟨h.1,fun x => (single_le_sum (f := q) (fun i _ => h.1 i)
      (mem_univ x)).trans_eq ht⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
