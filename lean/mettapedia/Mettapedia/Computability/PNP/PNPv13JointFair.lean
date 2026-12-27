import Mettapedia.Computability.PNP.PNPv13JointBias

/-!
# Exact criterion for all assignments of a nonempty gauge block
-/

noncomputable section
namespace Mettapedia.Computability.PNP.V13Joint

open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open scoped Classical
set_option autoImplicit false

attribute [local instance] V13QuantitativeEnsemble.worldFintype
variable {E : V13QuantitativeEnsemble} {θ : E.Parameter} {m t : ℕ} {j : E.TargetCoord θ m t}

open Mettapedia.Combinatorics.WitnessRigidity

variable {b : ℝ} {coherent : Prop}
variable {Y₀ Y₁ : E.Public θ m t} {u v : E.Prefix θ m t} {r : E.Probe θ m t}
variable {S C : E.World θ m t → E.World θ m t → Prop}
variable {J : Finset (E.GaugeCoord θ m t)} {γ : E.gaugeAssignment J}
variable {d : Bool} {Y : E.Public θ m t}
variable [LinearOrder (World j false)] [LinearOrder (World j true)]

theorem left_exact (hJ : J.Nonempty) :
    (∀ γ d, Safe j (leftTest Y₀ Y₁ u v J γ d)) ↔
      SortedBudget.Constant (prefixAt j true Y₁ v) ∨
      ReadOn j false Y₀ u J ∧ SortedBudget.Opposed (prefixAt j false Y₀ u) (prefixAt j true Y₁ v) := by
  simp_rw [left_gate,SortedBudget.fair,bias_support hJ]
  constructor
  · intro h
    apply or_iff_not_imp_left.mpr
    intro hn
    obtain ⟨x,_⟩ : ∃ x, prefixAt j true Y₁ v x := by
      by_contra! h
      exact hn (.inr h)
    let a : E.gaugeAssignment J := fun i => E.gaugeValue x.val i.val
    exact ⟨(read_iff hJ).mp (fun γ => ((h γ).resolve_left hn).1),((h a).resolve_left hn).2⟩
  · rintro (hc|⟨hr,ho⟩) γ
    · exact .inl hc
    · exact .inr ⟨hr.one _,ho⟩

theorem right_exact (hJ : J.Nonempty) :
    (∀ γ d, Safe j (rightTest Y₀ Y₁ u v J γ d)) ↔
      SortedBudget.Constant (prefixAt j false Y₀ u) ∨
      ReadOn j true Y₁ v J ∧ SortedBudget.Opposed (prefixAt j true Y₁ v) (prefixAt j false Y₀ u) := by
  simp_rw [right_gate,SortedBudget.fair,bias_support hJ]
  constructor
  · intro h
    apply or_iff_not_imp_left.mpr
    intro hn
    obtain ⟨x,_⟩ : ∃ x, prefixAt j false Y₀ u x := by
      by_contra! h
      exact hn (.inr h)
    let a : E.gaugeAssignment J := fun i => E.gaugeValue x.val i.val
    exact ⟨(read_iff hJ).mp (fun γ => ((h γ).resolve_left hn).1),((h a).resolve_left hn).2⟩
  · rintro (hc|⟨hr,ho⟩) γ
    · exact .inl hc
    · exact .inr ⟨hr.one _,ho⟩

theorem left_empty (hJ : ¬J.Nonempty) (γ : E.gaugeAssignment J) :
    ∀ d, Safe j (leftTest Y₀ Y₁ u v J γ d) := by
  rw [left_gate,SortedBudget.fair]
  have hz (x : World j false) : bias j false Y₀ u J γ x = 0 := by
    have hg : gauge J γ x.val := fun i hi => (hJ ⟨i,hi⟩).elim
    simp [bias,bit,hg,not_nonempty_iff_eq_empty.mp hJ]
  exact .inr ⟨.inl (fun _ => (hz _).ge),fun x _ _ _ h => (h (hz x)).elim⟩

theorem right_empty (hJ : ¬J.Nonempty) (γ : E.gaugeAssignment J) :
    ∀ d, Safe j (rightTest Y₀ Y₁ u v J γ d) := by
  rw [right_gate,SortedBudget.fair]
  have hz (x : World j true) : bias j true Y₁ v J γ x = 0 := by
    have hg : gauge J γ x.val := fun i hi => (hJ ⟨i,hi⟩).elim
    simp [bias,bit,hg,not_nonempty_iff_eq_empty.mp hJ]
  exact .inr ⟨.inl (fun _ => (hz _).ge),fun x _ _ _ h => (h (hz x)).elim⟩


end Mettapedia.Computability.PNP.V13Joint
