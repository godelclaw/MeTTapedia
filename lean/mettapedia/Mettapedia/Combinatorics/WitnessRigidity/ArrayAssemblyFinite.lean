import Mettapedia.Combinatorics.WitnessRigidity.ArrayAssemblyPrepare

/-!
# Two quantitative bounds for the same assembly of plane rows
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAssembly
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane TwoFamilies

variable {G J I K : Type} {b r l n p d s m w u k t v : ℕ}

variable [Fintype J] [NeZero s] {H : Schedule G J b r l}


variable [Fintype G]

theorem finite_array (H : Schedule G J b r l) (hv : 2 ≤ v)
    (hp : v ≤ Fintype.card G*n) (hn : 2 ≤ n)
    (ht : 2 ≤ t) (hk : n ≤ t*(u/2))
    (h : Good s b) (hs : n ≤ s*w)
    (hw : Capacity b r n s m w u)
    (he : n ≤ (ArrayPlane.covers (trace (s := s) b) m).card^(r*l)) :
    arrayMinimum (Fin v) u ≤ Fintype.card J*s^2 + Fintype.card G*t.choose 2 + 1 := by
  obtain ⟨D,hd⟩ := prepare H hs he
  obtain ⟨V,hc,hu,hh,hy⟩ := D.combine h hw ht hk
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin v) ≤ Fintype.card (G × Fin n) by simpa using hp)
  exact ((trimmed f hc hu).2 (by simpa) (hy hd hn)).trans (Nat.add_le_add_right hh _)

theorem finite_pairs (H : Schedule G J b 0 l)
    (hp : v ≤ Fintype.card G*n)
    (ht : 2 ≤ t) (hk : n ≤ t*(u/2))
    (h : Good s b) (hs : n ≤ s*w) (hw : b*w ≤ u) :
    pairMinimum (Fin v) u ≤ Fintype.card J*s^2 + Fintype.card G*t.choose 2 := by
  obtain ⟨D⟩ := core_only H hs
  have hh : Capacity b 0 n s 0 w u := by
    simpa [Capacity] using Nat.mul_le_mul_left (s^2) hw
  obtain ⟨V,hc,hu,hv,_⟩ := D.combine h hh ht hk
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin v) ≤ Fintype.card (G × Fin n) by simpa using hp)
  exact (trimmed f hc hu).1.trans hv

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAssembly
