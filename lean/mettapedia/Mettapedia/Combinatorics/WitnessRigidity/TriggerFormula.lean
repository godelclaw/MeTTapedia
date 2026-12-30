import Mettapedia.Combinatorics.WitnessRigidity.PrefixValidity
import Mettapedia.Combinatorics.WitnessRigidity.TriggerUnbounded

/-!
# A linear number of prefix symbols with one occurrence per varying bit
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead Isolation FiberLift SkipLaw ProbeProjection FiberReserve FiberCorner SkipProgram Replication PrefixFormula
open scoped Classical

noncomputable section

variable {E I : Type} {r : ℕ}

def budget (v n r : ℕ) := PrefixFormula.budget v n (1+100*r*2)

theorem call_test (T : I → Finset E) (a : Setting E r) (i : I) (ht : (T i).card ≤ 100) :
    Test (1+100*r*2) (Calls T a i) := by
  have hh (j : Site E r) : Test 1 (fun y => Hit a y j) := by
    by_cases h : a j = some true
    · exact ⟨Form.atom j,le_rfl,fun _ => by simp [Hit,h,Form.eval]⟩
    exact ⟨Form.bit false,le_rfl,fun _ => by simp [Hit,h,Form.eval]⟩
  obtain ⟨f,hf,he⟩ := any_test (P := fun j y => Hit a y j) (n := 1)
    ((T i) ×ˢ (univ : Finset (Fin r))) (fun j _ => hh j)
  rw [card_product,card_univ,Fintype.card_fin] at hf
  exact ⟨f,hf.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)) _),he⟩

variable [Fintype I] [Fintype E] {b : ℕ} {R : Type} [Fintype R]

theorem formula (e : Tag (Site E r) ↪ Bits R)
    {T : I → Finset E} (ht : ∀ i, (T i).card ≤ 100)
    (hb : budget (Fintype.card I) (Fintype.card (Site E r)) r ≤ b) :
    Encodes T (dom e b) (sat e b) := by
  intro a
  obtain ⟨f,hf,hu,he⟩ := build (center a) (Calls T a) (fun i => call_test T a i (ht i))
  have hn : f.uses.Nodup := by rw [hu]; exact nodup_toList _
  obtain ⟨p,hp,hw⟩ := Form.wire e (hf.trans hb) hn
  refine ⟨p,hp,fun x => ⟨(hw x).1,?_⟩⟩
  funext y
  exact propext (((hw x).2 y).trans (he x y))

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
