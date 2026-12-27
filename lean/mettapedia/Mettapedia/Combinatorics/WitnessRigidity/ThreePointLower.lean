import Mettapedia.Combinatorics.WitnessRigidity.ThreePointWitness

/-!
# Recovering an ordered law from monotone Boolean observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
open Finset JointTest LinearBudget
open scoped Classical

variable {X I : Type*} [Lattice X]
variable {f : X → ℝ} {x y z : X}

noncomputable section

/-- The expected statistics determine the mass of enough upper sets
to witness every failure of the order. -/
def Observes [Fintype X] (p q : X → ℝ) :=
  ∀ x y, ¬ x ≤ y → ∃ A : X → Prop, (∀ a b, a ≤ b → A a → A b) ∧ A x ∧ ¬ A y ∧
    mean p (bit A) = mean q (bit A)

variable [Fintype X] {p q : X → ℝ}

def tail (p : X → ℝ) (x : X) := mean p (bit fun y => ¬ y ≤ x)

theorem tail_le (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hs : Sorted p) (h : Observes p q) (x : X) : tail p x ≤ tail q x := by
  let S := univ.filter fun z => 0 < p z ∧ ¬z ≤ x
  by_cases hn : S.Nonempty
  · obtain ⟨z,hz,hmin⟩ := exists_minimal hn
    obtain ⟨hz',hz''⟩ := (mem_filter.mp hz).2
    obtain ⟨A,ha,h₀,h₁,he⟩ := h z x hz''
    have ht : tail p x ≤ mean p (bit A) := by
      apply sum_le_sum
      intro i _
      rcases (hp i).eq_or_lt with hi|hi
      · simp [← hi]
      by_cases hw : i ≤ x
      · simp [bit,hw]
        split <;> first | exact hi.le | exact le_rfl
      have hh : z ≤ i := (hs z hz' i hi).elim id fun hle =>
        hmin (mem_filter.mpr ⟨mem_univ _,hi,hw⟩) hle
      simp [bit,hw,ha z i hh h₀]
    apply (ht.trans_eq he).trans
    apply mean_mono hq
    intro i
    by_cases hw : i ≤ x
    · have hne : ¬A i := fun hi => h₁ (ha i x hw hi)
      simp [bit,hw,hne]
    · by_cases hi : A i <;> simp [bit,hw,hi]
  · have hh (i : X) (hi : 0 < p i) : i ≤ x :=
      not_not.mp fun h => hn ⟨i,mem_filter.mpr ⟨mem_univ _,hi,h⟩⟩
    apply sum_le_sum
    intro i _
    by_cases hw : i ≤ x
    · simp [bit,hw]
    · have he := (hp i).eq_of_not_lt fun h => hw (hh i h)
      simpa [bit,hw,← he] using hq i

theorem pointwise (he : ∀ x, mean p (bit fun y => y ≤ x) = mean q (bit fun y => y ≤ x)) :
    p = q := by
  by_contra hn
  let S := univ.filter fun x => p x ≠ q x
  have hh : S.Nonempty := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  obtain ⟨x,hx,hmin⟩ := exists_minimal hh
  have hz : mean p (bit fun y => y ≤ x) - mean q (bit fun y => y ≤ x) = p x - q x := by
    rw [mean,mean,← sum_sub_distrib,sum_eq_single x]
    · simp [bit]
    · intro y _ hne
      by_cases h : y ≤ x
      · have hy : p y = q y := by
          by_contra hs
          exact hne (le_antisymm h (hmin (mem_filter.mpr ⟨mem_univ _,hs⟩) h))
        rw [hy,sub_self]
      · simp [bit,h]
    · simp
  rw [he,sub_self] at hz
  exact (mem_filter.mp hx).2 (sub_eq_zero.mp hz.symm)

end

end Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
