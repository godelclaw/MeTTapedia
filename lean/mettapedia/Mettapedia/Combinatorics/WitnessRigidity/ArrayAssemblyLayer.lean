import Mettapedia.Combinatorics.WitnessRigidity.ArrayPlaneAssignment
import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesMinimum
import Mettapedia.Combinatorics.WitnessRigidity.ArrayDesignSchedule

/-!
# Combining disjoint groups of columns into bounded rows
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAssembly
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane TwoFamilies

variable {G J I K : Type} {b r l n p d s m w u k t v : ℕ}


def layer (A : Finset G) (f : A → Finset I) : Finset (G × I) :=
  univ.biUnion fun g : A => ({g.val} : Finset G) ×ˢ f g

theorem layer_mem {A : Finset G} {f : A → Finset I} {g : G} {i : I} :
    (g,i) ∈ layer A f ↔ ∃ hg : g ∈ A, i ∈ f ⟨g,hg⟩ := by
  constructor
  · intro hx
    obtain ⟨⟨a,ha⟩,_,hh⟩ := mem_biUnion.mp hx
    obtain ⟨he,h⟩ := mem_product.mp hh
    have hh' : g = a := mem_singleton.mp he
    subst g
    exact ⟨ha,h⟩
  · rintro ⟨hg,h⟩
    exact mem_biUnion.mpr ⟨⟨g,hg⟩,mem_univ _,mem_product.mpr ⟨mem_singleton_self _,h⟩⟩

theorem layer_cap (A : Finset G) (f : A → Finset I) (hc : ∀ g, v*(f g).card ≤ w) :
    v*(layer A f).card ≤ A.card*w := by
  refine (Nat.mul_le_mul_left v (card_biUnion_le ..)).trans ?_
  simp only [card_product,card_singleton,one_mul,mul_sum]
  exact (sum_le_sum fun g _ => hc g).trans (by simp)

theorem intercepts [NeZero s] (hc : n ≤ s*w) :
    ∃ f : Fin n → ZMod s, ∀ h : ZMod s, (univ.filter fun i => f i = h).card ≤ w := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card (ZMod s × Fin w) by simpa [ZMod.card] using hc)
  refine ⟨fun i => (e i).1,fun h => ?_⟩
  have hh := assigned e {h}
  simpa only [mem_singleton,card_singleton,one_mul] using hh

def slopes [Fintype J] (H : Schedule G J b r l) (j : J) : ↥(H.core j) ≃ Fin b :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,H.width])

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAssembly
