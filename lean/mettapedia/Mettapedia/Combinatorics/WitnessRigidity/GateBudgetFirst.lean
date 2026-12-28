import Mettapedia.Combinatorics.WitnessRigidity.GateBudgetEssential

/-!
# The prefix before the first negation preserves the input observation order
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GateBudget
open Finset InversionBatches SharedNot
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S T U D E : Pool X} {p q r f : X → Bool} {e : Y → X}
    {a b k n m i j : ℕ}

theorem binary_le {x y : X} (op : Bool) (hp : p x ≤ p y) (hq : q x ≤ q y) :
    binary op p q x ≤ binary op p q y := by
  apply Bool.le_iff_imp.mpr
  cases op
  · simp only [binary, Bool.false_eq_true, ↓reduceIte,Bool.or_eq_true]
    exact fun h => h.imp (Bool.le_iff_imp.mp hp) (Bool.le_iff_imp.mp hq)
  · simp only [binary, ↓reduceIte,Bool.and_eq_true]
    exact fun h => ⟨Bool.le_iff_imp.mp hp h.1,Bool.le_iff_imp.mp hq h.2⟩

theorem seen_start (S : Pool X) {x y : X} : Seen (start S) x y ↔ Seen S x y := by
  constructor
  · exact fun h _ hp => h _ (mem_union_left _ hp)
  · intro h p hp
    rcases mem_union.mp hp with hp|hp
    · exact h _ hp
    simp only [constants,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl <;> exact le_rfl

theorem Builds.preserves (h : Builds S T 0 n) {x y : X} (he : Seen S x y) : Seen T x y := by
  generalize heq : 0 = k at h
  induction h with
  | stop => exact he
  | bin op hp hq _ ih =>
    apply ih
    · intro r hr
      rcases mem_insert.mp hr with rfl|hr
      · exact binary_le op (he _ hp) (he _ hq)
      exact he _ hr
    · exact heq
  | inv => contradiction

theorem Builds.first (h : Builds S T (k+1) n) :
    ∃ U p a b, Builds S U 0 a ∧ p ∈ U ∧ Builds (insert (flip p) U) T k b ∧ n = a + b := by
  generalize heq : k+1 = l at h
  induction h with
  | stop => contradiction
  | bin op hp hq _ ih =>
    obtain ⟨U,p,a,b,h₁,h₂,h₃,h₄⟩ := ih heq
    exact ⟨U,p,a+1,b,.bin op hp hq h₁,h₂,h₃,by omega⟩
  | inv hp g =>
    cases heq
    exact ⟨_,_,0,_,.stop _,hp,g,by simp⟩

theorem Builds.eliminate (h : Builds S U 0 a) (hp : p ∈ U)
    (g : Builds (insert (flip p) U) T k b) (he : ¬ Varies (p ∘ e)) :
    Transfer e S T k (a+b) := by
  simpa using ((h.transfer e).chain (Transfer.free hp he)).chain (g.transfer e)

end

end Mettapedia.Combinatorics.WitnessRigidity.GateBudget
