import MettapediaFourColor.TwoTipPairedFan

/-!
# One exterior preparation repairs both shared-tip paths jointly

The two tips either are adjacent, or the first sees only rigid hats and
one additional vertex. One physical singleton exchange makes the tips
differ without changing the rigid hat field. Both arbitrary-length paths
then reconstruct against exactly the same final exterior and hub colour.
-/
namespace FourColor.TwoTipPairedFanRepair

open SimpleGraph Color PairedFanReconstruction TwoTipPairedFan
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

noncomputable section

variable {V : Type*} {m n : ℕ} {H : SimpleGraph V} (a b extra : V)
  (hatA : Fin (m + 1) → V) (freeA : Fin m → V)
  (hatB : Fin (n + 1) → V) (freeB : Fin n → V)

def rigid : Set V := Set.range hatA ∪ Set.range hatB

variable (different : a ≠ b)
  (geometry : H.Adj a b ∨ ∀ w, H.Adj a w → w ∈ rigid hatA hatB ∨ w = extra)

include different geometry in
theorem repair (C : H.Coloring Color) (hub : Color)
    (atA : C a ≠ hub) (atB : C b ≠ hub)
    (hatsA : ∀ i, C (hatA i) = hub) (hatsB : ∀ i, C (hatB i) = hub) :
    ∃ D : H.Coloring Color, ∃ h : History C D, h.length ≤ 1 ∧
      ∃ F : (graph H a b hatA freeA hatB freeB).Coloring Color,
        (∀ v, F (.inl v) = D v) ∧ F (.inr none) = hub ∧
          ∀ v, v ≠ a → D v = C v := by
  have constant (w : V) (member : w ∈ rigid hatA hatB) : C w = hub := by
    rcases member with ⟨i,rfl⟩ | ⟨j,rfl⟩
    · exact hatsA i
    · exact hatsB j
  obtain ⟨D,h,length,ends,hats,avoid,unchanged⟩ := TwoTipFanPreparation.prepare C
    (rigid hatA hatB) hub a b extra different atA constant geometry
  obtain ⟨F,exterior,core⟩ := TwoTipPairedFan.reconstruct H a b hatA freeA hatB freeB D hub
    (avoid a atA) (avoid b atB)
    (fun i => hats _ (Or.inl ⟨i,rfl⟩)) (fun j => hats _ (Or.inr ⟨j,rfl⟩)) ends
  exact ⟨D,h,length,F,exterior,core,unchanged⟩

end
end FourColor.TwoTipPairedFanRepair
