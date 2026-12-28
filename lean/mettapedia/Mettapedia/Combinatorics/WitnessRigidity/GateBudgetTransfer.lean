import Mettapedia.Combinatorics.WitnessRigidity.GateBudgetBinary

/-!
# Restricting a circuit with a simultaneous certificate for every output demand
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GateBudget
open Finset InversionBatches SharedNot
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S T U D E : Pool X} {p q r f : X → Bool} {e : Y → X}
    {a b k n m i j : ℕ}

def Transfer (e : Y → X) (S T : Pool X) (k n : ℕ) :=
  ∃ i j, i ≤ k ∧ j ≤ n ∧ Builds (pull e S) (pull e T) i j ∧ Tracks e S T n j

theorem Transfer.chain (h : Transfer e S T k n) (g : Transfer e T U a b) :
    Transfer e S U (k+a) (n+b) := by
  obtain ⟨_,_,hi,hj,hb,ht⟩ := h
  obtain ⟨_,_,hi',hj',hb',ht'⟩ := g
  exact ⟨_,_,Nat.add_le_add hi hi',Nat.add_le_add hj hj',hb.chain hb',ht.chain ht'⟩

theorem Transfer.bin (e : Y → X) (op : Bool) (hp : p ∈ S) (hq : q ∈ S) :
    Transfer e S (insert (binary op p q) S) 0 1 := by
  by_cases h : Varies (p ∘ e) ∧ Varies (q ∘ e)
  · refine ⟨0,1,le_rfl,le_rfl,?_,tracks_keep op hp hq h.1 h.2⟩
    rw [pull_insert]
    exact .bin op (pull_wire e hp) (pull_wire e hq) (.stop _)
  · have hs : binary op p q ∘ e ∈ pull e S := by
      by_cases ha : Varies (p ∘ e)
      · rw [binary_swap]
        exact binary_known op hp (fun hb => h ⟨ha,hb⟩)
      exact binary_known op hq ha
    refine ⟨0,0,le_rfl,by decide,?_,tracks_save e op hp hq⟩
    rw [pull_known hs]
    exact .stop _

theorem Transfer.inv (e : Y → X) (hp : p ∈ S) :
    Transfer e S (insert (flip p) S) 1 0 := by
  refine ⟨1,0,le_rfl,le_rfl,?_,tracks_inv e hp⟩
  rw [pull_insert]
  exact .inv (pull_wire e hp) (.stop _)

theorem Transfer.free (hp : p ∈ S) (h : ¬ Varies (p ∘ e)) :
    Transfer e S (insert (flip p) S) 0 0 := by
  have hn : ¬ Varies (flip p ∘ e) := by
    rintro ⟨x,y,hxy⟩
    exact h ⟨x,y,fun he => hxy (congrArg Bool.not he)⟩
  refine ⟨0,0,le_rfl,le_rfl,?_,tracks_inv e hp⟩
  rw [pull_known (pull_fixed hn)]
  exact .stop _

theorem Builds.transfer (h : Builds S T k n) (e : Y → X) : Transfer e S T k n := by
  induction h with
  | stop => exact ⟨0,0,le_rfl,le_rfl,.stop _,Tracks.stop _ _⟩
  | bin op hp hq _ ih =>
    simpa [Nat.add_comm] using (Transfer.bin e op hp hq).chain ih
  | inv hp _ ih =>
    simpa [Nat.add_comm] using (Transfer.inv e hp).chain ih

end

end Mettapedia.Combinatorics.WitnessRigidity.GateBudget
