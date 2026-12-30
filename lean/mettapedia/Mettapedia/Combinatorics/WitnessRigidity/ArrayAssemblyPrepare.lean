import Mettapedia.Combinatorics.WitnessRigidity.ArrayAssemblyTrim

/-!
# Producing the data from a count of available point covers
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAssembly
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane TwoFamilies

variable {G J I K : Type} {b r l n p d s m w u k t v : ℕ}

variable [Fintype J] [NeZero s] {H : Schedule G J b r l}


omit [NeZero s] in
theorem coords_card (H : Schedule G J b r l) (g : G) :
    Fintype.card ↥(coords H g) = r*l := by
  rw [Fintype.card_coe]
  exact H.frequency _

theorem prepare (H : Schedule G J b r l) (hs : n ≤ s*w)
    (hv : n ≤ (ArrayPlane.covers (trace (s := s) b) m).card^(r*l)) :
    ∃ D : Data H n s m w, D.Distinct := by
  obtain ⟨f,hh⟩ := intercepts hs
  have he (g : G) : Fintype.card (Fin n) ≤
      (ArrayPlane.covers (trace (s := s) b) m).card^Fintype.card ↥(coords H g) := by
    rwa [Fintype.card_fin,coords_card]
  choose Z hi hb using fun g => tuples (he g)
  exact ⟨⟨f,hh,Z,hb⟩,hi⟩

theorem core_only (H : Schedule G J b 0 l) (hs : n ≤ s*w) :
    Nonempty (Data H n s 0 w) := by
  obtain ⟨f,hh⟩ := intercepts hs
  have he (g : G) (j : ↥(coords H g)) : False := by
    have := Fintype.card_pos_iff.mpr (Nonempty.intro j)
    rw [coords_card,zero_mul] at this
    omega
  exact ⟨⟨f,hh,fun g _ j => (he g j).elim,fun g j => (he g j).elim⟩⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAssembly
