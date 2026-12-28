import Mettapedia.Combinatorics.WitnessRigidity.WitnessCountOrdinary

/-!
# Arbitrary two-input truth tables with unbounded reuse of intermediate wires
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost CommonPhase
open scoped Classical

variable {X Y Z W : Type*}

noncomputable section

variable {p r q n m i j t a b : ℕ}

variable {S T : Pool X} {f g h : X → Bool}

def gate (φ : Bool → Bool → Bool) (f g : X → Bool) (x : X) := φ (f x) (g x)

inductive Stage : Pool X → Pool X → ℕ → Prop
  | stop (S : Pool X) : Stage S S 0
  | step {S T : Pool X} {f g : X → Bool} {n : ℕ} (φ : Bool → Bool → Bool)
      (hf : f ∈ S) (hg : g ∈ S) (tail : Stage (insert (gate φ f g) S) T n) : Stage S T (n+1)

def Full (S : Pool X) (f : X → Bool) (s : ℕ) :=
  ∃ n T, n ≤ s ∧ Stage (start S) T n ∧ f ∈ T

theorem unary (hc : constants X ⊆ S) (hf : f ∈ S) (hn : GateBudget.flip f ∈ S)
    (φ : Bool → Bool) : φ ∘ f ∈ S := by
  have he : φ ∘ f =
      if φ false then (if φ true then fun _ => true else GateBudget.flip f)
      else (if φ true then f else fun _ => false) := by
    funext x
    cases h₁ : φ false <;> cases h₂ : φ true <;> cases h₃ : f x <;>
      simp [GateBudget.flip,h₁,h₂,h₃]
  rw [he]
  split <;> split
  · exact hc (by simp [constants])
  · exact hn
  · exact hf
  exact hc (by simp [constants])

theorem simulate_gate (hc : constants X ⊆ S) (hf : f ∈ S) (hg : g ∈ S)
    (φ : Bool → Bool → Bool) :
    ∃ U, Builds S U 2 3 ∧ insert (gate φ f g) S ⊆ U := by
  let V := insert (GateBudget.flip g) (insert (GateBudget.flip f) S)
  have hv : Builds S V 2 0 := .inv hf (.inv (mem_insert_of_mem hg) (.stop _))
  have hh (d) := unary (hc.trans hv.sub) (hv.sub hg)
    (show GateBudget.flip g ∈ V from mem_insert_self _ _) (φ d)
  let a := binary true (GateBudget.flip f) (φ false ∘ g)
  let b := binary true f (φ true ∘ g)
  have he : gate φ f g = binary false a b := by
    funext x
    cases h : f x <;> simp [gate,a,b,binary,GateBudget.flip,h]
  have hw : Builds V (insert (binary false a b) (insert b (insert a V))) 0 3 :=
    .bin true (mem_insert_of_mem (mem_insert_self _ _)) (hh false)
      (.bin true (mem_insert_of_mem (hv.sub hf)) (mem_insert_of_mem (hh true))
        (.bin false (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_self _ _) (.stop _)))
  rw [he]
  exact ⟨_,hv.chain hw,insert_subset (mem_insert_self _ _) (hv.sub.trans hw.sub)⟩

theorem Stage.compile (h : Stage S T n) (hc : constants X ⊆ S) :
    ∃ V, Builds S V (2*n) (3*n) ∧ T ⊆ V := by
  induction h with
  | stop => exact ⟨_,.stop _,Subset.refl _⟩
  | step φ hf hg _ ih =>
    obtain ⟨U,hu,h₁⟩ := simulate_gate hc hf hg φ
    obtain ⟨V,hv,h₂⟩ := ih (hc.trans (subset_insert _ _))
    obtain ⟨W,hw,h₃⟩ := hv.enlarge h₁
    exact ⟨W,by simpa [Nat.mul_succ,Nat.add_comm] using hu.chain hw,h₂.trans h₃⟩

theorem Full.size (h : Full S f n) : Size S f (5*n) := by
  obtain ⟨i,T,hi,ht,hf⟩ := h
  obtain ⟨V,hv,hv'⟩ := ht.compile (subset_union_right)
  exact ⟨_,_,by omega,V,hv,hv' hf⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
