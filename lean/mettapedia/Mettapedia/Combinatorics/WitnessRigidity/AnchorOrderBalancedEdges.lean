import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderRoundTable

/-!
# Balanced sets of directed edges and their price totals
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

namespace Fork

namespace Completion

variable {H L : ℕ} {t δ : ℝ} {f : X → ℝ}

namespace Concordance

variable {u : ℤ}

def total (S : Finset (X × X)) (c : X → X → ℝ) := ∑ e ∈ S, c e.1 e.2
def added (R : X → X → Prop) (S : Finset (X × X)) := (S.filter fun e => ¬ R e.1 e.2).card

structure Closed (S : Finset (X × X)) : Prop where
  alive : S.Nonempty
  moves : ∀ e ∈ S, e.1 ≠ e.2
  balance : ∀ g : X → ℝ, ∑ e ∈ S, g e.2 = ∑ e ∈ S, g e.1

variable {S : Finset (X × X)}

theorem Closed.cycle (C : Cycle R) : Closed (support C) := by
  refine ⟨card_pos.mp (by rw [length]; exact card_pos.mpr C.alive),
    fun _ e => (allowed e).2,?_⟩
  intro g
  simp only [support,sum_image (injective C).injOn,arc]
  exact Equiv.sum_comp C.step fun i => g i.val

theorem Closed.adjusted (hs : Closed S) (c : X → X → ℝ) (t : ℝ) (f : X → ℝ) :
    total S (adjust c t f) = t*total S c := by
  simp only [total,adjust,sum_add_distrib,sum_sub_distrib,mul_sum,hs.balance,
    sub_self,add_zero]

theorem whole_total (hc : integral (allEdges X) c H) (S : Finset (X × X)) :
    ∃ k : ℤ, total S c = k := by
  choose v hv using fun i j => (hc i j trivial).1
  refine ⟨∑ e ∈ S, v e.1 e.2,?_⟩
  rw [Int.cast_sum]
  exact sum_congr rfl fun e _ => hv e.1 e.2

theorem separated (ha : aligned R c H u) (hs : Closed S)
    (hj : 0 < added R S) (hb : 8*added R S ≤ H) :
    total S (fill R c u) < 0 ∨ 2*(added R S:ℝ) ≤ total S (fill R c u) := by
  let A := S.filter fun e => R e.1 e.2
  let B := S.filter fun e => ¬ R e.1 e.2
  have he : total S (fill R c u) = total A c + added R S*(u:ℝ) := by
    rw [total,← sum_filter_add_sum_filter_not (s := S) (fun e => R e.1 e.2)]
    have hb' : (added R S:ℝ) * u = ∑ _e ∈ B, (u:ℝ) := by
      rw [sum_const,nsmul_eq_mul]
      rfl
    rw [hb']
    exact congrArg₂ (· + ·) (sum_congr rfl fun e h => ite_eq_left (mem_filter.mp h).2)
      (sum_congr rfl fun e h => ite_eq_right (mem_filter.mp h).2)
  rw [he]
  exact separate (ha A fun e h => ⟨(mem_filter.mp h).2,hs.moves _ (mem_filter.mp h).1⟩) hj hb

end Concordance

end Completion

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
