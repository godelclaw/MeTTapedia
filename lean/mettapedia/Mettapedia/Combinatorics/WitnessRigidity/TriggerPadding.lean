import Mettapedia.Combinatorics.WitnessRigidity.TriggerBlocks

/-!
# A fixed prefix layout with any split into core and free coordinates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead Isolation FiberLift SkipLaw ProbeProjection FiberReserve FiberCorner SkipProgram Replication PrefixFormula PrefixFormula.Scale ProbeProjection.Rows SkipHosts
open scoped Classical

noncomputable section

variable {E X Z I : Type} {r : ℕ} {a : Setting E r}
variable {c : Site E r ⊕ X ≃ Z} {T : I → Finset E} {G : I → I → Prop}

theorem padded [Fintype I] [Fintype X] [Fintype Z] {b : ℕ} {R : Type} [Fintype R]
    (e : Tag Z ↪ Bits R) (c : Site E r ⊕ X ≃ Z)
    (ht : ∀ i, (T i).card ≤ 100) (hg : Represents T (Legal G))
    (hb : Trigger.budget (Fintype.card I) (Fintype.card Z) r ≤ b) :
    Expandable G T (blocks c) (dom e b) (sat e b) := by
  intro a z _
  obtain ⟨f,hf,hu,he⟩ := build z (fun i w => Calls T a i (readCore c w))
    (fun i => call_core T a c i (ht i))
  have hn : f.uses.Nodup := by rw [hu]; exact nodup_toList _
  obtain ⟨p,hp,hw⟩ := Form.wire e (hf.trans hb) hn
  refine ⟨p,hp,fun x => (hw x).1,?_⟩
  have heq : sat e b ∘ p.bit = alternatives c T a z := by
    funext x w
    exact propext (((hw x).2 w).trans (he x w))
  rw [heq]
  exact expanded hg _ _ _

abbrev Split (v r s : ℕ) :=
  Site (Labels v) r ⊕ Fin (arity v s) ≃ Site (Labels v) (r+s)

theorem split_exists (v r s : ℕ) : Nonempty (Split v r s) := by
  exact ⟨Fintype.equivOfCardEq (by rw [Fintype.card_sum,sites,sites,Fintype.card_fin]; simp [arity,mul_add])⟩

theorem extended_budget (v r s : ℕ) :
    Trigger.budget v (arity v (r+s)) r ≤ symbols v (r+s) := by
  unfold symbols Trigger.budget PrefixFormula.budget
  gcongr <;> omega

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
