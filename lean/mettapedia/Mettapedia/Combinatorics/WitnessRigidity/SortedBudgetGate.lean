import Mettapedia.Combinatorics.WitnessRigidity.SortedBudgetExchange

/-!
# For a conditional charge of one sign, only the rectangle matters
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SortedBudget
open Finset JointTest LinearBudget
open scoped Classical

variable {I : Type*}
noncomputable section

universe u
variable {X Y : Type u} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π ρ : X × Y → ℝ}
variable {f : X × Y → ℝ} {T : X × Y → Prop}
variable [LinearOrder X] [LinearOrder Y]
variable {a : X → ℝ} {V : Y → Prop}

def gate (a : X → ℝ) (V : Y → Prop) (z : X × Y) :=
  if V z.2 then a z.1 else 0

def Opposed (A : X → Prop) (V : Y → Prop) :=
  ∀ x y u v, A x → V y → ¬ A u → ¬ V v → ¬ ((x,y) ≤ (u,v) ∨ (u,v) ≤ (x,y))

omit [Fintype X] [Fintype Y] [LinearOrder X] [LinearOrder Y] in
theorem gate_neg (a : X → ℝ) (V : Y → Prop) : -gate a V = gate (-a) V := by
  ext z
  by_cases h : V z.2 <;> simp [gate,h]

omit [Fintype X] [Fintype Y] in
theorem Both.opposed (h : Both (gate a V)) : Opposed (fun x => a x ≠ 0) V := by
  intro x y u v hx hy hu hv hc
  have he : a u = 0 := not_not.mp hu
  have hh := h.exchange hc (by simp [gate,hv,he])
  simp [gate,hy,hv,hx] at hh

theorem Opposed.positive (h : Opposed (fun x => a x ≠ 0) V) (hn : ∀ x, 0 ≤ a x) :
    Fits Chain (gate a V) := by
  intro T ht
  apply passes_iff.mp
  by_cases hp : ∃ z, T z ∧ 0 < gate a V z
  · obtain ⟨⟨x,y⟩,ht₀,hp⟩ := hp
    have hy : V y := by by_contra he; simp [gate,he] at hp
    have hx : a x ≠ 0 := ne_of_gt (by simpa [gate,hy] using hp)
    let S := univ.filter fun i => a i ≠ 0
    have hs : S.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    obtain ⟨i,hi,hu⟩ := exists_min_image S a hs
    have hi₀ := lt_of_le_of_ne (hn i) (mem_filter.mp hi).2.symm
    apply Positive.passes
    refine ⟨fun u => if a u = 0 then 0 else a i,fun v => if V v then 0 else -a i,?_,?_⟩
    · intro u v
      by_cases h₀ : a u = 0
      · by_cases hv : V v <;> simp [gate,h₀,hv,hn]
      · by_cases hv : V v
        · simpa [gate,h₀,hv] using hu u (mem_filter.mpr ⟨mem_univ _,h₀⟩)
        · simp [gate,h₀,hv]
    · intro u v ht'
      by_cases hv : V v
      · by_cases h₀ : a u = 0 <;> simp [gate,h₀,hv,hi₀,hn]
      · have h₀ : a u ≠ 0 :=
          fun he => h x y u v hx hy (not_not.mpr he) hv (ht _ ht₀ _ ht')
        simp [gate,h₀,hv]
  · exact nonpositive fun z ht' => le_of_not_gt fun he => hp ⟨z,ht',he⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SortedBudget
