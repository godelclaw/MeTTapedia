import MettapediaFourColor.LocalPortFloodErase

/-!
# A failed exterior requires three large vertices inside and two outside
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable [H.LocallyFinite] [Fintype W] {Y X U : Finset W}

theorem EraseLow.five (erase : EraseLow H) (surf : Surface H) (side : Sides H) (sq : Square H)
    (wide : Broad H Y) (hole : ∃ w, w ∉ Y) (fail : ¬ FieldOn H Y) :
    5 ≤ (LargeFaces H).card := by
  classical
  obtain ⟨U,sub,⟨a,m⟩,hard,no⟩ := field_core surf.planar fail
  have inside := bank_subset sub wide
  obtain ⟨w,n⟩ := hole
  obtain ⟨_,j,y,e⟩ := wide.next n
  have seed : Reach H (bank H U) w := ⟨mt (@inside w) n,j,mt (@inside j) y,e⟩
  have blocked : ¬ Single H ∅ (bank H U) := by
    intro single
    have apart : Apart H ∅ (bank H U) := fun _ _ r => False.elim r.2
    obtain ⟨_,p,_⟩ := first_risk surf.connected surf.around surf.twice apart single seed
      ⟨a,on_bank m,fun t => t⟩
    exact p.2
  obtain ⟨X,ss,f⟩ := (loss_or_bank_fort surf.around side sq (Finset.subset_univ _) hard
    (fun i l => False.elim (l (Finset.mem_univ i)))
    (fun _ pin => False.elim pin.2)).resolve_left blocked
  have many := (f.empty ss).three
  unfold Single at blocked
  push Not at blocked
  obtain ⟨b,mb,free,i,k,bi,bk,off,away,ne⟩ := blocked
  have z : Block H ∅ (bank H U) b := ⟨mb,free,i,k,ne,bi,bk,off,away⟩
  have high := (z.bank_large hard).1
  have heavy {v} (bv : H.Adj b v) (out : v ∉ bank H U) : v ∈ LargeFaces H := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    by_contra! h
    obtain ⟨p,hp⟩ := erase high bv (by omega)
    exact no ⟨p,fun _ _ edge u t => hp edge (fun eq => out (eq ▸ on_bank u))
      (fun eq => out (eq ▸ on_bank t))⟩
  have card := Finset.card_le_card (Finset.insert_subset (heavy bi off)
    (Finset.insert_subset (heavy bk away)
      (show bank H U ∩ LargeFaces H ⊆ LargeFaces H from Finset.inter_subset_right)))
  rw [Finset.card_insert_of_notMem (by simp [off,ne]),
      Finset.card_insert_of_notMem (by simp [away])] at card
  omega

end Flood
end
end FourColor.Augment.Local.Port.Height
