import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphDual
import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphScore

/-!
# A complementary family of characters
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
open Finset CrossRead PortLine TripleCNF SkipLaw
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Eight

abbrev Freq := Option (Site ⊕ Site ⊕ Bool)

def turn (m : Plane) (j : Site) : Plane := fun i => m (i+j)

def mask : Freq → Plane
  | none => origin _
  | some (.inl j) => turn ![true,false,true,false,true,false,false,false] j
  | some (.inr (.inl j)) => turn ![true,false,true,false,false,false,false,false] j
  | some (.inr (.inr b)) => turn ![true,true,false,false,true,true,false,false] (if b then 1 else 0)

def multiplicity : Freq → ℤ
  | none => 12
  | some (.inl _) => 3
  | some (.inr _) => 2

def wave (t : Freq) := walsh (mask t)

theorem mass_dual : ∑ t, multiplicity t = 56 := by
  simp [Fintype.sum_option,Fintype.sum_sum_type,multiplicity]

theorem wave_pair (u v : Plane) :
    form multiplicity wave u v = spectrum mask multiplicity (add u v) := by
  unfold form wave spectrum
  apply sum_congr rfl
  intro t _
  rw [mul_assoc,← walsh_add]
  have hw (y z : Plane) : walsh y z = walsh z y := by
    apply prod_congr rfl
    intro i _
    cases y i <;> cases z i <;> decide
  rw [hw]

set_option maxHeartbeats 1500000 in
theorem cancels : ∀ w : Plane, Good w → w ≠ origin Site → spectrum mask multiplicity w = 0 := by
  apply all_words
  simp only [Good,Ne,funext_iff,spectrum,Fintype.sum_option,Fintype.sum_sum_type,
    Fintype.sum_bool,Site,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,walsh,
    Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  decide +kernel

theorem dual : Certificate (Opposite Related) multiplicity wave none 56 := by
  constructor
  · rintro (_|(_|_)) <;> simp [multiplicity]
  · exact trivial_character
  · intro y
    rw [wave_pair,add_self,spectrum_zero,mass_dual]
  intro y z hn
  have he : y ≠ z := fun h => hn (.inl h)
  have hr : Related y z := by_contra (fun h => hn (.inr h))
  rw [wave_pair]
  exact cancels _ ((iff_good ..).mp hr) (mt zero_iff.mp he)

end Eight

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
