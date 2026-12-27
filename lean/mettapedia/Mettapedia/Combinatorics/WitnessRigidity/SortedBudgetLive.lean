import Mettapedia.Combinatorics.WitnessRigidity.SortedBudgetClosed
import Mettapedia.Combinatorics.WitnessRigidity.JointTestSupport

/-!
# Restriction to positive-mass outcomes and conditional comparisons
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

theorem supported [LinearOrder (Live p)] [LinearOrder (Live q)]
    (hp : Law p) (hq : Law q) {F : I → X × Y → ℝ}
    (hf : ∀ i, Fits Chain (trim p q (F i))) :
    (∀ i, ∃ π, Joint p q π ∧ mean π (F i) ≤ 0) ↔
      ∃ π, Joint p q π ∧ ∀ i, mean π (F i) ≤ 0 := by
  constructor
  · intro h
    apply (trim_iff hp hq F).mpr
    have hh (i) : ∃ ρ, Joint (reduced p) (reduced q) ρ ∧ mean ρ (trim p q (F i)) ≤ 0 := by
      obtain ⟨_,hπ,he⟩ := h i
      exact ⟨_,hπ.trim_plan,(hπ.trim_mean _).trans_le he⟩
    obtain ⟨ρ,hρ,_,he⟩ := (common hp.reduced_law hq.reduced_law hf).mp hh
    exact ⟨ρ,hρ,he⟩
  · exact fun ⟨π,hπ,hi⟩ i => ⟨π,hπ,hi i⟩

variable [LinearOrder X] [LinearOrder Y]

omit [Fintype X] [Fintype Y] in
theorem Fits.swap (h : Fits Chain f) : Fits Chain (fun z : Y × X => f z.swap) := by
  intro T ht
  have hh : Chain (fun z : X × Y => T z.swap) := by
    intro z hz w hw
    exact (ht _ hz _ hw).imp (fun e => ⟨e.2,e.1⟩) (fun e => ⟨e.2,e.1⟩)
  obtain ⟨l,a,b,hl,ha,hb⟩ := h _ hh
  refine ⟨l,b,a,hl,?_,?_⟩
  · intro y x
    rw [add_comm]
    exact ha x y
  · intro y x hc
    rw [add_comm]
    exact hb x y hc

omit [Fintype X] [Fintype Y] in
theorem swap_iff : Fits Chain (fun z : Y × X => f z.swap) ↔ Fits Chain f :=
  ⟨fun h => h.swap,Fits.swap⟩

theorem sorted_iff :
    Fits Chain f ↔ ∀ ⦃p q π ρ⦄, Joint p q π → Joint p q ρ → Ordered ρ →
      mean π f ≤ 0 → mean ρ f ≤ 0 := by
  rw [← exact_criterion]
  constructor
  · exact fun h _ _ _ _ hπ hρ ho => h hπ hρ ho.meets
  · rintro h _ _ _ _ hπ hρ ⟨T,ht,hs⟩
    exact h hπ hρ fun z hz w hw => ht _ (hs _ hz) _ (hs _ hw)

end

end Mettapedia.Combinatorics.WitnessRigidity.SortedBudget
