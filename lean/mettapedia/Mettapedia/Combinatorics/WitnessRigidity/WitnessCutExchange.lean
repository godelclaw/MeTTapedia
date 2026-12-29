import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingCover
import Mettapedia.Combinatorics.WitnessRigidity.GapPromise
import Mettapedia.Combinatorics.WitnessRigidity.WitnessCutDivide

/-!
# Whole-tree exchange with a common message and one message per witness
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
open Finset CrossRead ProbeProjection Isolation SkipLaw SkipEdge SkipTrace SkipSparse SkipLoad PrefixFormula PrefixFormula.Form ProbeProjection.Rows FiniteCoupling RereadGap
open scoped Classical

noncomputable section

variable {I Y K : Type*} {U B Z : Finset I} {x z : Bits I} {a b : Scheme Y I}
variable {r t s n : ℕ}

variable {p q : Panel I Y} {y : Finset I → Bits I} {w : Bits Y}


variable {J M N : Type*} [Fintype I]

/-- After fixing common data and one test's data, arbitrary recombinations
from the cell agree with a single designated donor on that test. -/
structure Messages (R : Bits I → Y → Prop) (J M N : Type*) (s : ℕ) where
  owner : I → J
  base : J
  common : Bits I → M
  localMsg : Bits I → Y → N
  small : ∀ j, (ConflictHybrid.part owner univ j).card ≤ 100*s
  exchange : ∀ (u : J → Bits I) (w : Y), (∀ j k, common (u j) = common (u k)) →
    (∀ j k, localMsg (u j) w = localMsg (u k) w) →
    (R (u base) w ↔ R (ConflictHybrid.assemble owner u) w)

def Panel.finalOwner (p : Panel I Y) (U : Finset I) (i : I) :=
  if i ∈ p.closed then p.owner i else if i ∈ U then U \ p.closed else {i}

omit [Fintype I] in
theorem Correct.member (h : Correct p a B U r t)
    (ht : (U \ p.closed).card ≤ t) (hs : 0 < t) (i : I) :
    i ∈ p.finalOwner U i ∧ (p.finalOwner U i).card ≤ 2*t := by
  unfold Panel.finalOwner
  split
  · next hi => exact h.small i hi
  · next hi =>
      split
      · next hu => exact ⟨mem_sdiff.mpr ⟨hu,hi⟩,by omega⟩
      simp only [mem_singleton,card_singleton]
      exact ⟨trivial,by omega⟩

theorem Correct.parts (h : Correct p a B U r t)
    (ht : (U \ p.closed).card ≤ t) (hs : 0 < t) (j : Finset I) :
    (ConflictHybrid.part (p.finalOwner U) univ j).card ≤ 2*t := by
  let T := ConflictHybrid.part (p.finalOwner U) univ j
  change T.card ≤ _
  by_cases hn : T.Nonempty
  · obtain ⟨i,hi⟩ := hn
    have hh := (h.member ht hs i).2
    rw [show p.finalOwner U i = j by simpa [T,ConflictHybrid.part] using hi] at hh
    refine (card_le_card ?_).trans hh
    intro k hk
    rw [← show p.finalOwner U k = j by simpa [T,ConflictHybrid.part] using hk]
    exact (h.member ht hs k).1
  simp [not_nonempty_iff_eq_empty.mp hn]

variable {R : Bits I → Bits Y → Prop}

def Panel.messages (h : Correct p a ∅ (scope a) r (50*s))
    (ht : (scope a \ p.closed).card ≤ 50*s) (hs : 0 < s) (hr : Tracks R a ∅) :
    Messages R (Finset I) (↥p.common → Bool) (↥p.tests → Bool) s where
  owner := p.finalOwner (scope a)
  base := scope a \ p.closed
  common u i := u i.val
  localMsg u w c := evalAt c.val u w
  small j := (h.parts ht (by omega) j).trans (by omega)
  exchange u w hc hl := by
    have he : p.Agrees u w :=
      fun j k => ⟨fun i hi => congrFun (hc j k) ⟨i,hi⟩,
        fun c hc => congrFun (hl j k) ⟨c,hc⟩⟩
    symm
    apply hr _ _ (by simp [AgreeOn])
    apply h.eval he
    intro i hi
    simp only [ConflictHybrid.assemble,Panel.read,Panel.finalOwner,ite_eq_left hi]
    split <;> rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
