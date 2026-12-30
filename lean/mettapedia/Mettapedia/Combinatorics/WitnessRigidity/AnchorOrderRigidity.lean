import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderTight

/-!
# Rigidity up to a change of units and a potential in the mixed-sign case
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

def Mixed (R : X → X → Prop) (c : X → X → ℝ) :=
  (∃ C : Cycle R, 0 < C.weight c) ∧ (∃ D : Cycle R, D.weight c < 0)

def OnCycles (R : X → X → Prop) (c p : X → X → ℝ) :=
  ∃ (t : ℝ) (f : X → ℝ), 0 < t ∧
    ∀ C : Cycle R, ∀ e ∈ support C, p e.1 e.2 = adjust c t f e.1 e.2

theorem rigid (hm : Mixed R c) (h : Certificate R c p) (h' : Certificate R p c) :
    OnCycles R c p := by
  obtain ⟨t,f,ht,he⟩ := h
  obtain ⟨u,g,hu,hg⟩ := h'
  have loop (C : Cycle R) : C.weight c ≤ (u*t)*C.weight c := by
    rw [mul_assoc]
    exact (quotient hg C).trans (mul_le_mul_of_nonneg_left (quotient he C) hu)
  obtain ⟨⟨C,hC⟩,⟨D,hD⟩⟩ := hm
  have h1 : 1 ≤ u*t := le_of_mul_le_mul_right (by rw [one_mul]; exact loop C) hC
  have h2 : u*t ≤ 1 := le_of_mul_le_mul_right (by
    rw [one_mul,mul_neg,neg_le_neg_iff]
    exact loop D) (neg_pos.mpr hD)
  have heq := le_antisymm h2 h1
  have hp : 0 < t := lt_of_le_of_ne ht (by intro h; rw [← h,mul_zero] at heq; norm_num at heq)
  refine ⟨t,f,hp,fun E => (tight he E).mp (le_antisymm (quotient he E) ?_)⟩
  have hl := mul_le_mul_of_nonneg_left (quotient hg E) ht
  rw [← mul_assoc,mul_comm t u,heq,one_mul] at hl
  exact hl

theorem OnCycles.weights (h : OnCycles R c p) :
    ∃ t : ℝ, 0 < t ∧ ∀ C : Cycle R, C.weight p = t*C.weight c := by
  obtain ⟨t,f,ht,he⟩ := h
  refine ⟨t,ht,fun C => ?_⟩
  rw [← adjusted C c t f,over_edges,over_edges]
  exact sum_congr rfl (he C)

variable [Fintype X]

theorem rigidity (hc : Normal c) (hp : Normal p) (hm : Mixed R c) :
    Refines R c R p ∧ Refines R p R c ↔ OnCycles R c p := by
  rw [duality hc hp,duality hp hc]
  refine ⟨fun h => rigid hm h.1 h.2,?_⟩
  intro h
  obtain ⟨t,ht,he⟩ := h.weights
  obtain ⟨f,hf⟩ := scalar hc hp (fun C => (he C).le)
  have hh (C : Cycle R) : C.weight c ≤ t⁻¹*C.weight p := by
    rw [he,inv_mul_cancel_left₀ ht.ne']
  obtain ⟨g,hg⟩ := scalar hp hc hh
  exact ⟨⟨t,f,ht.le,hf⟩,⟨t⁻¹,g,(inv_pos.mpr ht).le,hg⟩⟩

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
