import Mettapedia.Combinatorics.WitnessRigidity.NibbleWaste
import Mettapedia.Combinatorics.WitnessRigidity.NibbleContainment

/-!
# The distributional invariant for the nibble process
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Nibble
open Finset PromiseDepth Concentration Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}


variable [Fintype E] {w : E → Bool}
variable {R : Finset E}


variable [Fintype V] [Fintype X] {C : X → Finset E}


structure Process (H : E → Finset V) (k : ℕ) (D δ ε : ℝ) (t : ℕ)
    (μ : X → ℝ) (F : X → Finset V) (C : X → Finset E) : Prop where
  valid : ∀ i, Valid H (C i) (F i)
  live : Accurate μ F k (target k ε t) (error k ε δ t)
  thin : Sparse μ C (t*(ε/D))
  discarded : mean μ (fun i => waste k (C i) (F i)) ≤
    Fintype.card V * (k*t*ε^2)

theorem one_waste (hv : Valid H R L) (g : Regular H k D δ) (hp : 0 ≤ ε) :
    mean (marks E (chance D ε)) (fun w => waste k (collect H L R w) (rest H L w)) ≤
      waste k R L + k * (Fintype.card V * ε^2) := by
  have hm := marks_law E (chance_nn g.pos hp) (chance_one _ _)
  apply (mean_mono hm (hv.waste_le g)).trans
  rw [mean_add,mean_const hm,mean_smul]
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (g.waste hp) (by positivity))

theorem Process.next (r : Process H k D δ ε t μ F C) (g : Regular H k D δ)
    (hp : 0 ≤ ε) :
    Process H k D δ ε (t+1) (step E D ε μ) (advance H F) (accum H F C) := by
  refine ⟨fun z => (r.valid z.1).update z.2,r.live.advance g hp,?_,?_⟩
  · rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact r.thin.update r.live.dist g.pos hp H F
  rw [step,tensor_mean]
  apply (mean_mono r.live.dist (fun i => one_waste (r.valid i) g hp)).trans
  rw [mean_add,mean_const r.live.dist]
  push_cast
  linarith [r.discarded]

end

end Mettapedia.Combinatorics.WitnessRigidity.Nibble
