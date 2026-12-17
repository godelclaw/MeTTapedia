import Mettapedia.Combinatorics.WitnessRigidity.TriadSelect

/-!
# Removing one site from each exceptional triple
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Triad

open Lift

variable {I : Type*} [DecidableEq I] {B : Finset (Finset I)} {d : ℕ}

def star (B : Finset (Finset I)) (i : I) := B.filter (fun t => i ∈ t)

def heavy [Fintype I] (B : Finset (Finset I)) (d : ℕ) :=
  univ.filter (fun i => d < #(star B i))

theorem incidence [Fintype I] (three : ∀ t ∈ B, #t = 3) (d : ℕ) :
    #(heavy B d) * (d+1) ≤ 3 * #B := by
  calc
    _ = ∑ _ ∈ heavy B d, (d+1) := by simp
    _ ≤ ∑ i ∈ heavy B d, #(star B i) :=
      sum_le_sum (fun i h => (mem_filter.mp h).2)
    _ ≤ ∑ i, #(star B i) := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = ∑ i, ∑ t ∈ B, if i ∈ t then 1 else 0 := by simp [sum_boole,star]
    _ = ∑ t ∈ B, #t := by rw [sum_comm]; simp
    _ = _ := by rw [sum_const_nat three,mul_comm]

theorem cover (A : Finset I) (outside : ∀ b ∈ B, ¬b ⊆ A) :
    ∃ D : Finset I, #D ≤ #B ∧ (∀ i ∈ A, i ∉ D) ∧ ∀ b ∈ B, ∃ i ∈ b, i ∈ D := by
  have p (b : B) : ∃ i ∈ b.val, i ∉ A := by
    by_contra! h
    exact outside b b.property h
  choose f hf miss using p
  refine ⟨univ.image f,by simpa using (card_image_le (s := univ) (f := f)),?_,?_⟩
  · intro j a h
    obtain ⟨b,_,rfl⟩ := mem_image.mp h
    exact miss b a
  intro b g
  exact ⟨f ⟨b,g⟩,hf _,mem_image_of_mem _ (mem_univ _)⟩

theorem remove (three : ∀ t ∈ B, #t = 3) {A : Finset I} (small : #A ≤ 3) (good : A ∉ B)
    (cheap : ∀ i ∈ A, #(star B i) ≤ d) :
    ∃ D : Finset I, #D ≤ #A*d ∧ (∀ i ∈ A, i ∉ D) ∧
      ∀ i ∈ A, ∀ b ∈ B, i ∈ b → ∃ j ∈ b, j ∈ D := by
  have t : ∀ b ∈ A.biUnion (star B), ¬b ⊆ A := by
    intro b h q
    obtain ⟨i,_,p⟩ := mem_biUnion.mp h
    have e := (mem_filter.mp p).1
    exact good (eq_of_subset_of_card_le q (by rw [three _ e]; exact small) ▸ e)
  obtain ⟨D,a,k,l⟩ := cover A t
  refine ⟨D,a.trans (card_biUnion_le.trans ?_),k,fun i hi b hb h => ?_⟩
  · exact (sum_le_sum cheap).trans (by simp)
  exact l b (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hb,h⟩⟩)

end Triad
end Mettapedia.Combinatorics.WitnessRigidity
