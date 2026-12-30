import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphQuotient
import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphWalsh
import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphCycle

/-!
# A five-bit quotient and five available colors at each word
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
open Finset CrossRead PortLine TripleCNF SkipLaw
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Eight

abbrev Short := Bits (Fin 5)

def direction : Fin 5 → Short :=
  ![![true,false,false,false,false],
    ![false,true,false,false,false],
    ![false,false,true,false,false],
    ![false,false,false,true,false],
    ![true,true,true,true,false]]

def petal : Fin 5 → Short :=
  ![![false,false,false,false,false],
    ![true,true,false,false,false],
    ![true,false,true,false,false],
    ![true,false,false,true,false],
    ![false,true,true,true,false]]

def Joined (y : Short) := y 4 = true ∨ ∃ j, y = direction j

theorem petal_injective : Function.Injective petal := by
  unfold Function.Injective
  simp only [funext_iff]
  decide +kernel

theorem disjoint : ∀ i j, ¬ Joined (add (petal i) (petal j)) := by
  unfold Joined
  simp only [funext_iff]
  decide +kernel

theorem zero_free : ¬ Joined (origin _) := by
  unfold Joined
  simp only [funext_iff]
  decide +kernel

theorem five : Multiple (Adjacent Joined) 5 (translates petal) := by
  simpa only [Fintype.card_fin] using translated petal_injective disjoint

def sum4 (a b c d : Bool) := xor (xor a b) (xor c d)

def project (w : Plane) : Short :=
  ![sum4 (w 4) (w 5) (w 6) (w 7), sum4 (w 2) (w 3) (w 4) (w 7),
    xor (w 2) (w 6), sum4 (w 3) (w 4) (w 5) (w 6), sum4 (w 1) (w 3) (w 5) (w 7)]

theorem add_four : ∀ a b c d e f g h, sum4 (xor a e) (xor b f) (xor c g) (xor d h) =
    xor (sum4 a b c d) (sum4 e f g h) := by decide +kernel

theorem project_add (y z : Plane) : project (add y z) = add (project y) (project z) := by
  have two_bits : ∀ a b c d : Bool, xor (xor a c) (xor b d) = xor (xor a b) (xor c d) :=
    by decide
  funext i
  fin_cases i <;> first | exact add_four _ _ _ _ _ _ _ _ | exact two_bits _ _ _ _

set_option maxHeartbeats 800000 in
theorem maps : ∀ w : Plane, Good w → w ≠ origin Site → Joined (project w) := by
  apply all_words
  unfold Good Joined
  simp only [Ne,funext_iff]
  decide +kernel

theorem respects : Respects Related (Adjacent Joined) project := by
  intro y z hr hn
  have hh := maps _ ((iff_good ..).mp hr) (mt zero_iff.mp hn)
  rw [project_add] at hh
  refine ⟨.inr hh,fun he => zero_free ?_⟩
  rwa [he,add_self] at hh

end Eight

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
