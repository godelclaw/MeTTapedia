import Mettapedia.Combinatorics.WitnessRigidity.GapVolume
import Mettapedia.Combinatorics.WitnessRigidity.FiberReserveCompiler

/-!
# Spending labels, reserve sites and residual width in one inequality
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
open Finset CrossRead SkipProgram ResidualMemory FiberMonitor SkipLaw SkipTrace SkipLoad FiniteCoupling
open scoped Classical

noncomputable section


variable {I A B : Type} [Fintype I] [AddCancelCommMonoid B] {G : I → I → Prop}
variable {side : I → Bool} {v : A → I → B} {a : A → B} {l h q b : ℕ}
variable {Q : A → Type} {P : ∀ j, Machine I (Q j)}

abbrev Root (I : Type) [Fintype I] (h : ℕ) := ↥(RereadGap.ball I h)

def outcome (P : ∀ j, Machine I (Q j)) (v : A → I → B) (a : A → B)
    (r : A × Root I h) :=
  Wins (runWith (P r.1) (v r.1) (a r.1) r.2.val)

theorem expand (hc : Covers G (fun j => cell (v j) (a j)) (fun j => Wins (P j)))
    (hf : ∀ j, Family (P j) (v j) (a j) h) :
    Covers G (fun r : A × Root I h => cell (v r.1) (a r.1)) (outcome P v a) := by
  constructor
  · intro x hx
    obtain ⟨j,hj,hx⟩ := hc.positive x hx
    obtain ⟨S,hs,hw⟩ := (hf j).covers x hx hj
    exact ⟨(j,⟨S,RereadGap.mem_ball.mpr hs⟩),hw,hx⟩
  rintro ⟨j,S⟩ x hw hx
  exact hc.negative j x ((hf j).sound _ _ hw) hx

variable [Fintype A] [∀ j, Fintype (Q j)]

theorem tradeoff (hh : Hard G side l) (hs : ∀ i j, G i j → G j i) (ha : Across G side)
    (hc : Covers G (fun j => cell (v j) (a j)) (fun j => Wins (P j)))
    (hp : ∀ j, On (P j) (cell (v j) (a j))) (hf : ∀ j, Family (P j) (v j) (a j) h)
    {w : A → ℕ} (hw : ∀ j, Width (cell (v j) (a j)) (w j))
    (hr : Fintype.card A * (RereadGap.ball I h).card < 2^l) :
    ∃ j, 2^(3*l+1) < volume (Fintype.card I) (Fintype.card (Q j)*3^h + 1)*w j := by
  by_contra! hsmall
  apply hr.not_ge
  have he := expand hc hf
  have ht := he.cost hh hs ha
    (fun r => branch_size (hp r.1) r.2.val) (fun r => hw r.1)
  simp only [Fintype.card_prod,Root,Fintype.card_coe] at ht
  apply ht
  intro r
  have hh : r.2.val.card ≤ h := RereadGap.mem_ball.mp r.2.property
  refine le_trans ?_ (hsmall r.1)
  unfold volume
  gcongr
  omega
end

end Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
