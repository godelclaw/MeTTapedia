import Mettapedia.Combinatorics.WitnessRigidity.SortedBudgetCuts

/-!
# The exact test for forbidden pair demands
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

/-- Closure under the two ordered pairings of any two legal pairs. -/
def Stable (R : X × Y → Prop) :=
  ∀ x y u v, (x,y) ≤ (u,v) ∨ (u,v) ≤ (x,y) →
    R (x,v) → R (u,y) → R (x,y) ∧ R (u,v)

variable {R : X × Y → Prop}

omit [Fintype X] [Fintype Y] in
theorem Stable.cut (h : Stable R) (ht : Chain T) {x : X} {y : Y}
    (hz : T (x,y)) (hn : ¬ R (x,y)) : Cut R T (x,y) := by
  by_cases hx : ∃ v, R (x,v)
  · by_cases hy : ∃ u, R (u,y)
    · by_cases he : ∃ v, y ≤ v ∧ R (x,v)
      · obtain ⟨w,hw,hr⟩ := he
        obtain ⟨k,hk⟩ := hy
        refine ⟨fun i => x ≤ i,fun j => j ≤ y,le_rfl,le_rfl,?_,?_⟩
        · rintro u v huv ⟨hu,hv⟩
          by_cases hku : x ≤ k
          · exact hn (h _ _ _ _ (.inl ⟨hku,hw⟩) hr hk).1
          have hky := h k v u y (.inl ⟨(le_of_not_ge hku).trans hu,hv⟩) hk huv
          exact hn (h _ _ _ _ (.inl ⟨hu,hw⟩) hr hky.2).1
        · intro u v huv
          exact (ht _ hz _ huv).imp (fun h => h.1) (fun h => h.2)
      · obtain ⟨w,hw⟩ := hx
        have hwy : w ≤ y := le_of_not_ge fun h => he ⟨w,h,hw⟩
        refine ⟨fun i => i ≤ x,fun j => y ≤ j,le_rfl,le_rfl,?_,?_⟩
        · rintro u v huv ⟨hu,hv⟩
          exact he ⟨v,hv,(h u w x v (.inl ⟨hu,hwy.trans hv⟩) huv hw).2⟩
        · intro u v huv
          exact (ht _ huv _ hz).imp (fun h => h.1) (fun h => h.2)
    · refine ⟨fun _ => True,fun j => j = y,trivial,rfl,?_,fun _ _ _ => .inl trivial⟩
      rintro u v huv ⟨_,rfl⟩
      exact hy ⟨_,huv⟩
  · refine ⟨fun i => i = x,fun _ => True,rfl,trivial,?_,fun _ _ _ => .inr trivial⟩
    rintro u v huv ⟨rfl,_⟩
    exact hx ⟨_,huv⟩

theorem excluded :
    Fits Chain (bit fun z => ¬ R z) ↔ Stable R := by
  constructor
  · intro h x y u v hc hx hy
    have hh := h.exchange hc (by simp [bit,hx,hy])
    by_cases h₀ : R (x,y)
    · by_cases h₁ : R (u,v)
      · exact ⟨h₀,h₁⟩
      · norm_num [bit,h₀,h₁] at hh
    · by_cases h₁ : R (u,v) <;> norm_num [bit,h₀,h₁] at hh
  · intro h T ht
    apply passes_iff.mp
    exact passes_of_cuts fun _ hz hn => h.cut ht hz hn

end

end Mettapedia.Combinatorics.WitnessRigidity.SortedBudget
