import Mathlib.Data.Fin.Tuple.Sort
import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandPartition

/-!
# Reverse sorting preserves the largest range of loads
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {G H : Finset I} {Z : I → Finset J} {X Y : Finset J}


def SpreadAtMost (f : Fin r → ℕ) (k : ℕ) := ∀ i j, f i ≤ f j+k

theorem opposite {f h : Fin r → ℕ} (hf : SpreadAtMost f k) (hh : SpreadAtMost h k) :
    ∃ σ : Equiv.Perm (Fin r), SpreadAtMost (fun i => f i+h (σ i)) k := by
  let a := Tuple.sort f
  let b := Tuple.sort (fun i => OrderDual.toDual (h i))
  have ha : Monotone (f ∘ a) := Tuple.monotone_sort _
  have hb : Antitone (h ∘ b) := Tuple.monotone_sort (fun i => OrderDual.toDual (h i))
  refine ⟨a.symm.trans b,?_⟩
  intro i j
  obtain ⟨i,rfl⟩ := a.surjective i
  obtain ⟨j,rfl⟩ := a.surjective j
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  rcases le_total i j with hij|hji
  · have he : f (a i) ≤ f (a j) := ha hij
    have := hh (b i) (b j)
    omega
  have he : h (b i) ≤ h (b j) := hb hji
  have := hf (a i) (a j)
  omega

theorem arrange (G : Finset I) (f : I → Fin r → ℕ)
    (hf : ∀ i ∈ G, SpreadAtMost (f i) k) :
    ∃ σ : I → Equiv.Perm (Fin r),
      SpreadAtMost (fun c => ∑ i ∈ G, f i (σ i c)) k := by
  induction G using Finset.induction_on with
  | empty => exact ⟨fun _ => Equiv.refl _,fun _ _ => by simp⟩
  | @insert a G ha ih =>
    obtain ⟨σ,hσ⟩ := ih (fun i hi => hf i (mem_insert_of_mem hi))
    obtain ⟨τ,hτ⟩ := opposite hσ (hf a (mem_insert_self ..))
    refine ⟨Function.update σ a τ,?_⟩
    have he (c : Fin r) : (∑ i ∈ insert a G, f i (Function.update σ a τ i c)) =
        (∑ i ∈ G, f i (σ i c)) + f a (τ c) := by
      rw [sum_insert ha,Function.update_self,add_comm]
      congr 1
      exact sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (show i ≠ a from fun h => ha (h ▸ hi))]
    intro c d
    dsimp only
    rw [he,he]
    exact hτ c d

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
