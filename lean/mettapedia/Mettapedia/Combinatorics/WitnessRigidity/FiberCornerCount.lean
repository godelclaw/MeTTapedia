import Mettapedia.Combinatorics.WitnessRigidity.FiberCornerCharge

/-!
# A joint price for states, promises and the number of skipped-site reserves
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberCorner
open Finset CrossRead SkipLaw SkipTrace PercentRead FiberMonitor FiberReserve SkipProgram SkipSparse SkipLoad Replication
open scoped Classical

noncomputable section


variable {I A : Type} [Fintype I] {G : I → I → Prop}
variable {V Q : A → Type} [∀ j, AddCancelCommMonoid (V j)]
variable {v : ∀ j, I → V j} {s : ∀ j, V j} {M : ∀ j, Machine I (Q j)}
variable {C : Type} [Fintype C] {side : I → Bool} {paint : I × I → C}
variable {b h r k l D : ℕ}

/-- Multiple programs can cover an independent word. Just one needs an
in-budget acceptance. Any acceptance inside a cell has to be sound. -/
structure Solves (G : I → I → Prop) (v : ∀ j, I → V j) (s : ∀ j, V j)
    (M : ∀ j, Machine I (Q j)) (r : ℕ) : Prop where
  positive : ∀ x, Legal G x → ∃ j, cell (v j) (s j) x ∧ Within (M j) x r
  negative : ∀ j x, cell (v j) (s j) x → ResidualMemory.Wins (M j) x → Legal G x

variable [Fintype A] [∀ j, Fintype (Q j)] [Nonempty I]

theorem Solves.count (hm : Solves G v s M r) (hg : Host G side paint k) (ht : Rich G)
    (hb : 2 ≤ b) (hk : Fintype.card I < b*k)
    (hn : PercentRead.divisor b (Fintype.card C) ^ 2 ≤ Fintype.card I)
    (hv : ∀ j, Short (v j) h) (hr : 7500400*(r+101*h) ≤ 79200 * Fintype.card I) :
    (2^(Fintype.card I / PercentRead.divisor b (Fintype.card C)))^(b+1) <
      (RereadGap.ball I h).card * ∑ j, Fintype.card (Q j)^(b+1) := by
  have hb' : 0 < b := by omega
  have : Nontrivial (Fin b) := ⟨⟨⟨0,hb'⟩,⟨1,hb⟩,by simp⟩⟩
  let Y := Root I h × (Σ j, Fin (b+1) → Q j)
  let d : Y → Fin b → Block I := fun y => window (M y.2.1) y.2.2
  let S : Y → Bits I → Prop := fun y => Selected (d y) (v y.2.1) (s y.2.1) y.1.val
  let blocks := fun y : Y => pad (d y) (boundary G y.1.val)
  have hc : ∀ y, Corners G (blocks y) (S y) := fun y =>
    local_sound hg.sym (valid hb' _ (hm.negative y.2.1)) _
  have hk' : 0 < k := Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt hk)
  have hh (x) (hx : Legal G x) (_ : Plenty G x) :
      ∃ y, S y x ∧ PercentRead.Fits G (blocks y) x k := by
    obtain ⟨j,hx,hj⟩ := hm.positive x hx
    obtain ⟨σ,T,hs,he,hf⟩ := fit hg.degree hj hk hx (hv j) hr
    exact ⟨(⟨T,RereadGap.mem_ball.mpr hs⟩,⟨j,σ⟩),he,hf⟩
  have hr' := corner_count hg hk' ht hc hh hn
  simpa only [Y,Root,Fintype.card_prod,Fintype.card_sigma,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_coe] using hr'

end

end Mettapedia.Combinatorics.WitnessRigidity.FiberCorner
