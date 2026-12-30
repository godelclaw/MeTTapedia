import Mettapedia.Combinatorics.WitnessRigidity.WalkMixMove

/-!
# Reserving equal columns for independent scalar coefficients
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WalkMix
open Finset CrossRead AddressMix
open scoped Classical

noncomputable section

variable {p : ℕ} [NeZero p]

variable {D : Type} [Fintype D]

variable {Y V : Type} [AddCommGroup V] [Module (ZMod p) V] {U : Finset Y}
variable {u : Y → V} {v : D → V} {e : D × Fin (steps p) ↪ Y}

def synth (v : D → V) (x : D → ZMod p) : V := ∑ i, x i • v i

def sites (e : D × Fin (steps p) ↪ Y) := univ.image e

omit [NeZero p] in
theorem selected (he : ∀ i t, u (e (i,t)) = v i) (w : Bits Y) (z : Block D p) :
    sumBits u (sites e) (move e w (flip e w z)) = synth v (vector z) := by
  rw [sumBits,sites,sum_image e.injective.injOn]
  rw [Fintype.sum_prod_type,synth]
  refine sum_congr rfl fun i _ => ?_
  rw [vector,residue,sum_smul]
  apply sum_congr rfl
  intro t _
  rw [move_at,he]
  cases z i t <;> simp

omit [NeZero p] in
theorem apart (he : ∀ i t, u (e (i,t)) = v i) (hu : sites e ⊆ U)
    (w : Bits Y) (z : Block D p) :
    sumBits u U (move e w (flip e w z)) =
      sumBits u (U \ sites e) w + synth v (vector z) := by
  rw [← selected he w z]
  unfold sumBits
  rw [← sum_sdiff hu]
  apply congrArg (· + _)
  apply sum_congr rfl
  intro j hj
  rw [move_off]
  simpa [sites] using (mem_sdiff.mp hj).2

theorem result [Fintype V] [Fintype Y] (hp : 1 < p) (hd : Fintype.card D ≤ p)
    (he : ∀ i t, u (e (i,t)) = v i) (hu : sites e ⊆ U)
    (hv : Function.Bijective (synth v (p := p))) :
    Near p (sumBits u U) := by
  apply rows (move e) (permute e)
  intro w
  let t := (Equiv.ofBijective _ hv).trans (Equiv.addLeft (sumBits u (U \ sites e) w))
  apply (block hp hd).transport (flip e w) t
  intro z
  exact apart he hu w z

end

end Mettapedia.Combinatorics.WitnessRigidity.WalkMix
