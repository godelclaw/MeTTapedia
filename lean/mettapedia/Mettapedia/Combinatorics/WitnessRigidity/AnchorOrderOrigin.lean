import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderDirected

/-!
# Preserving strict signs with one arbitrarily small nonzero integer entry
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

variable {G : Paths} {u w V Z : ℕ} {v q : G.Values H}

theorem part_nonneg (f : X → ℝ) (i : X) : 0 ≤ part f i := sub_nonneg.mpr (Int.floor_le _)

theorem Ready.protect (h : Ready R c p H L t δ f) (hn : Near R c H) (hH : 2 ≤ H) :
    ∃ g : X → ℝ, Ready R c p H L t δ g ∧ Same R c (shift p g) := by
  obtain ⟨i,j,hi⟩ := hn.exceptional
  let k := if 0 < c i j then i else j
  let g := fun a => f a - f k
  have hh : Ready R c p H L t δ g := h.move _
  have hz : part g k = 0 := by simp [part,whole,g]
  refine ⟨g,hh,?_⟩
  intro a b hg he
  rcases hi _ _ hg he with hs|⟨rfl,rfl⟩
  · exact hh.large hg he (by rw [hs]; exact_mod_cast hH)
  rw [hh.price hg he]
  rcases le_abs.mp (hn.nonzero _ _ hg he) with h₁|h₁
  · have hp : 0 < c a b := by linarith
    have hu : part g a = 0 := (show k = a by simp [k,hp]) ▸ hz
    apply mul_pos hp
    linarith [mul_le_mul_of_nonneg_left h₁ hh.multiplier,part_nonneg g b,hh.step,hh.multiplier]
  have hp : ¬ 0 < c a b := by linarith
  have hu : part g b = 0 := (show k = b by simp [k,hp]) ▸ hz
  apply mul_pos_of_neg_of_neg (by linarith)
  linarith [mul_le_mul_of_nonneg_left h₁ hh.multiplier,part_nonneg g a,hh.high,hh.low]

theorem Valid.ready (h : Valid v L u w) (hm : 2*(G.l+G.x) < L) (hn : Near G.graph v.cost H) :
    ∃ c p t δ f, Ready G.graph c p H L t δ f ∧ Near G.graph c H := by
  obtain ⟨q,t,δ,f,V,Z,hl,hi,hx,hf⟩ := h.data
  rcases hl.off_middle (by have := G.left; omega) hm with hh|hh
  · exact ⟨v.cost,q.cost,t,δ,f,⟨hi,hx,hh,hl.upper⟩,hn⟩
  refine ⟨reverse v.cost,remainder q.cost v.cost,1-t,δ,f,⟨?_,hx.reverse,hh,
    by linarith [hl.lower]⟩,hn.reverse⟩
  refine ⟨G.refl,rev_normal v.norm,rem_normal q.norm v.norm,rev_integral v.bounded,?_,hf,
    hx.reverse.band (rev_normal v.norm) (rem_normal q.norm v.norm) hl.step.le,
    by linarith [hl.upper,hl.step],hl.step,hl.length,
    height h.positive (by linarith [hl.lower]) hl.step.le⟩
  intro i j hg
  exact ⟨q.fee i j - v.fee i j,by simp [remainder,Paths.Values.cost]⟩

end Completion

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
