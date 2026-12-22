import Mathlib.Tactic.Linarith
import Mettapedia.Combinatorics.WitnessRigidity.RadoSelection

/-!
# Transitivity forces the minimum rank density on the full set
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Rado
open scoped Classical
open Finset Module
variable {I V : Type*} {K : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

variable [Fintype I] {A : I → Set V}

/-- One-sided rank inequalities suffice, with no group structure required. -/
def Symmetric (K : Type*) [Field K] [Module K V] (A : I → Set V) :=
  ∀ i j, ∃ e : Equiv.Perm I, e i = j ∧
    ∀ s, size K A (s.map e.toEmbedding) ≤ size K A s

theorem Symmetric.density (h : Symmetric K A) (s : Finset I) :
    #s * size K A univ ≤ Fintype.card I * size K A s := by
  let f := fun t : Finset I =>
    (t.card : ℤ) * size K A univ - (Fintype.card I : ℤ) * size K A t
  obtain ⟨a,_,m⟩ := exists_max_image univ f univ_nonempty
  have maxf (t) := m t (mem_univ t)
  let U := univ.filter (fun t => f t = f a)
  have mem (t) : t ∈ U ↔ f t = f a := by simp [U]
  obtain ⟨b,v,w⟩ := exists_max_image U Finset.card ⟨a,(mem a).mpr rfl⟩
  have hb := (mem b).mp v
  have largest (t : Finset I) (ht : f a ≤ f t) : t ⊆ b := by
    have r := submodular K A b t
    have l := card_union_add_card_inter b t
    have sub : f b + f t ≤ f (b ∪ t) + f (b ∩ t) := by
      have u := congrArg (fun x : ℕ => (x : ℤ) * size K A univ) l
      have k := Nat.mul_le_mul_left (Fintype.card I) r
      have k' := Int.ofNat_le.mpr k
      simp only [Int.natCast_add] at u
      simp only [Nat.cast_add,Nat.cast_mul] at k'
      unfold f
      linarith
    have eq : f (b ∪ t) = f a := by
      have m₁ := maxf (b ∪ t)
      have m₂ := maxf (b ∩ t)
      omega
    have eq' := eq_of_subset_of_card_le subset_union_left (w _ ((mem _).mpr eq))
    exact subset_union_right.trans (le_of_eq eq'.symm)
  have nz : f a ≤ 0 := by
    rcases b.eq_empty_or_nonempty with eb|⟨i,hi⟩
    · rw [← hb,eb]
      simp [f]
      exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have full : b = univ := by
      apply eq_univ_of_forall
      intro j
      obtain ⟨e,he,le⟩ := h i j
      apply largest (b.map e.toEmbedding) _ (mem_map.mpr ⟨i,hi,he⟩)
      rw [← hb]
      unfold f
      rw [card_map]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (le b))
        (Int.natCast_nonneg _)) _
    rw [← hb,full]
    simp [f]
  have z := (maxf s).trans nz
  unfold f at z
  exact_mod_cast sub_nonpos.mp z

end Mettapedia.Combinatorics.WitnessRigidity.Rado
