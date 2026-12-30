import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphFour
import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphScore
import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphCopies

/-!
# An exponential separation of filter count from all clique bounds
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
open Finset CrossRead PortLine TripleCNF SkipLaw
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Eight

variable {J A K V : Type*} [Fintype J] [Fintype A] {n : ℕ}
variable {s : Slots (J × Site) (J × Site) n} {e : (J × Site → Bits A) → V}

abbrev Conflict (s : Slots (J × Site) (J × Site) n) :=
  At s (A := A) (repeatBits J (fun _ => true))

omit [Fintype A] in
theorem degree (p : J × Site) : (nb (copies J edge) p).card = 2 := by
  obtain ⟨j,i⟩ := p
  rw [copy_card,two]

theorem maximum (hs : Listing s (copies J edge)) :
    Maximum (Conflict (A := A) s) (4 ^ (Fintype.card J * Fintype.card A)) := by
  rw [Conflict,copies_eq hs,← Fintype.card_prod]
  exact (four.power (J × A)).pull _

theorem filters [Fintype K] (hs : Listing s (copies J edge)) (he : Function.Injective e)
    {F : K → Finset V} (ha : Anchors (Conflict s) e F) :
    14 ^ (Fintype.card J * Fintype.card A) ≤
      Fintype.card K * 3 ^ (Fintype.card J * Fintype.card A) := by
  obtain ⟨g,hg⟩ := ha.colors (center _ _) he
  rw [Conflict,copies_eq hs] at hg
  rw [← Fintype.card_prod]
  exact lower (hg.back (e := split J Site A))

theorem exponential [Fintype K] [Nonempty J] [Nonempty A] (hs : Listing s (copies J edge))
    (he : Function.Injective e) {F : K → Finset V} (ha : Anchors (Conflict s) e F) :
    4 ^ (Fintype.card J * Fintype.card A) < Fintype.card K := by
  have hh := filters hs he ha
  have hl : 12 ^ (Fintype.card J * Fintype.card A) < (14 : ℕ) ^ (Fintype.card J * Fintype.card A) :=
    Nat.pow_lt_pow_left (by decide) (Nat.ne_of_gt (Nat.mul_pos Fintype.card_pos Fintype.card_pos))
  have := hl.trans_le hh
  rw [show (12 : ℕ) = 4*3 from rfl,mul_pow] at this
  exact lt_of_mul_lt_mul_right this (Nat.zero_le _)

theorem eight (hs : Listing s (copies J edge)) (he : Function.Injective e) :
    ∃ F : ((J × A) → (Bool × Bool) × Bool) → Finset V, Anchors (Conflict s) e F := by
  apply (colors_iff (center _ _) he).mpr
  rw [copies_eq hs]
  exact ⟨_,(colors.repeat _).transfer _⟩

end Eight

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
