import Mettapedia.Combinatorics.WitnessRigidity.CommonPhaseBinary

/-!
# Restricting to one or two prefixes preserves the binary savings
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CommonPhase
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S T U : Pool X} {p q r f : X → Bool} {k a b s t i j n m : ℕ}
variable {F G : Pool X} {u v : X → ℕ}

variable {d l : ℕ} {x y : X} {e : Y → X}

universe w

/-- On any section, group the negation prefixes by a single bit.
One negation buys both polarities if needed. The same transcript works
for every section and every number of retained low bits. -/
theorem transcript (h : Builds S T k n) :
    ∃ u : X → ℕ, (∀ x, u x < 2^k) ∧
      (∀ ⦃x y⦄, Seen S x y → u x ≤ u y ∧ (u x = u y → Seen T x y)) ∧
      ∀ (Y : Type w) (e : Y → X) d z a, Fibres u d e z →
        (a = 0 → Both (pull e S) z) → Transfer e S T (d+a) n := by
  induction h with
  | stop =>
    refine ⟨fun _ => 0,fun _ => Nat.zero_lt_one,
      fun _ _ he => ⟨le_rfl,fun _ => he⟩,?_⟩
    exact fun _ e _ _ _ _ _ => ⟨0,0,Nat.zero_le _,le_rfl,.stop _,Tracks.stop e _⟩
  | @bin S T k n p q op hp hq _ ih =>
    obtain ⟨u,hu,hm,hg⟩ := ih
    refine ⟨u,hu,?_,?_⟩
    · have he : Respects (Seen S) (binary op p q) :=
        fun _ _ hxy => binary_le _ (hxy _ hp) (hxy _ hq)
      rwa [seen_add he] at hm
    · intro Y e d z a hs hb
      have hh := hg _ e d z a hs (fun he => (hb he).grow (subset_insert _ _))
      simpa [Nat.add_comm] using (Transfer.bin e op hp hq).chain hh
  | @inv S T k n p hp g ih =>
    obtain ⟨u,hu,hm,hg⟩ := ih
    refine ⟨headBit p k u,?_,fun _ _ hxy => head_mono hp hu hm hxy,?_⟩
    · intro x
      have := hu x
      rw [pow_succ,headBit]
      split <;> omega
    · intro Y e d z a hs hb
      by_cases hd : d ≤ k
      · have he := fun y w h => head_eq hu hd (hs y w h)
        have h₁ := fun y w h => (he y w h).1
        have h₂ : Fibres u d e z := fun y w h => (he y w h).2
        by_cases hv : Varies (p ∘ e)
        · have hh := hg _ e d z 0 h₂ (fun _ => both_after hp hv h₁)
          cases a with
          | zero => simpa using (reuse hp hv h₁ (hb rfl)).chain hh
          | succ a =>
            obtain ⟨i,j,hi,hj,hc,ht⟩ := (Transfer.inv e hp).chain hh
            exact ⟨i,j,by omega,by omega,hc,by simpa using ht⟩
        have hh := hg _ e d z a h₂ (fun he => (hb he).grow (subset_insert _ _))
        simpa using (Transfer.free hp hv).chain hh
      obtain ⟨i,j,h₁,h₂,h₃,h₄⟩ := (Builds.inv hp g).transfer e
      exact ⟨i,j,by omega,h₂,h₃,h₄⟩

theorem observe_start (S : Pool X) : Seen (start S) = Seen S :=
  funext fun _ => funext fun _ => propext (seen_start S)

/-- Charging only a subset of the outputs still permits one transcript
for the whole circuit. The cost of the projected computation is recorded
for every original demand, including intermediate wires. -/
theorem joint_trace (h : Joint S F k s) :
    ∃ (u : X → ℕ) (T : Pool X) (n : ℕ), (∀ x, u x < 2^k) ∧ F ⊆ T ∧ n ≤ s ∧
      (∀ ⦃x y⦄, Seen S x y → u x ≤ u y ∧ (u x = u y → Seen F x y)) ∧
      ∀ (Y : Type w) (e : Y → X) d z a, Fibres u d e z →
        (a = 0 → Both (pull e (start S)) z) → Transfer e (start S) T (d+a) n := by
  obtain ⟨i,n,T,hi,hn,hg,hf⟩ := h
  obtain ⟨u,hu,hm,ht⟩ := transcript hg
  rw [observe_start] at hm
  exact ⟨u,T,n,fun x => lt_of_lt_of_le (hu x) (Nat.pow_le_pow_right (by decide) hi),hf,hn,
    fun _ _ he => ⟨(hm he).1,fun h _ hq => (hm he).2 h _ (hf hq)⟩,ht⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.CommonPhase
