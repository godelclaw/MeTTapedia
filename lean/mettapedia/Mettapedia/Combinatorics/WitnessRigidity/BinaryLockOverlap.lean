import Mettapedia.Combinatorics.WitnessRigidity.BinaryLockImage

/-!
# Which physical addresses must be live on the represented inputs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
open Finset CrossRead Real ReadProduct FiniteCoupling SkipLaw SkipTrace SkipLoad RereadGap SkipProgram ProbeProjection ResidualMemory
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I J Q A K : Type} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {p : Wiring I J} {M : Machine J Q} {out : Q → K}
variable {ok : Bits I → K → Prop} {yes : K → Prop} {l b h : ℕ}

variable [Fintype Q] [Fintype J]

def overlap (p : Wiring I J) (M : Machine J Q) (q : Q) :=
  univ.filter (fun j => p.tap j ≠ none ∧ Used p M q j ∧ Next p M q j)

theorem covered (p : Wiring I J) (M : Machine J Q) (q : Q) :
    live (p.pull M) (atState (p.pull M)) q ⊆
      p.support (overlap p M q) ∪ Replication.aliases p univ := by
  intro i hi
  obtain ⟨j,k,hj,hk,ej,ek⟩ := both hi
  by_cases h : j = k
  · subst k
    exact mem_union_left _ ((p.mem_support _ _).mpr ⟨j,mem_filter.mpr
      ⟨mem_univ _,by simp [ej],hj,hk⟩,ej⟩)
  exact mem_union_right _ (Replication.mem_aliases.mpr ⟨j,mem_univ _,k,mem_univ _,h,ej,ek⟩)

theorem Solves.common_state (hs : Solves G p M) (hg : ResidualMemory.Hard G side l)
    (hq : Fintype.card Q ≤ 2^l) :
    ∃ q, 2^(2*l) < (questions p M q).card ∧
      l < (overlap p M q).card + (Replication.aliases p univ).card := by
  obtain ⟨ha,hu⟩ := hs.pull
  obtain ⟨q,h₁,h₂⟩ := hg.bottleneck ha hu (states _) hq
  have he := (card_le_card (covered p M q)).trans (card_union_le _ _)
  have hc : (p.support (overlap p M q)).card ≤ (overlap p M q).card :=
    (Nat.le_add_right _ _).trans ((p.account _).le.trans (card_filter_le _ _))
  exact ⟨q,h₁.trans_le (card_le_card (consistent p M q)),
    h₂.trans_le (he.trans (Nat.add_le_add_right hc _))⟩

theorem Solves.single (hs : Solves G p M) (hg : ResidualMemory.Hard G side l)
    (hq : Fintype.card Q ≤ 2^l) (hp : p.Separate univ) :
    ∃ q, 2^(2*l) < (questions p M q).card ∧ l < (overlap p M q).card := by
  simpa only [(Replication.aliases_empty _ _).mpr hp,card_empty,Nat.add_zero] using
    hs.common_state hg hq

end

end Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
