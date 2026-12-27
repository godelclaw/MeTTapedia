import MettapediaFourColor.LocalPortFloodAnchorLonely

/-!
# Removing a connected patch exposes a colourable exterior unless large faces cluster
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable [H.LocallyFinite] [Fintype W] {Y X : Finset W}

/-- Only the surviving large faces count. The intermediate
vertices on paths of length two can lie anywhere in the map. -/
def CrowdedOn (H : SimpleGraph W) [H.LocallyFinite] (Y : Finset W) :=
  ∃ X ⊆ Y, X.Nonempty ∧ ∀ a ∈ X, 7 ≤ H.degree a ∧
    TwoOf (Shared H X a) ∧ TwoOf (CloseTo H X a)

omit [Fintype W] in
theorem CrowdedOn.global (h : CrowdedOn H Y) : CrowdedHigh H := by
  obtain ⟨X,_,g⟩ := h
  exact ⟨X,g⟩

theorem Fort.empty (f : Fort H ∅ Finset.univ X) (sub : X ⊆ Y) : CrowdedOn H Y := by
  refine ⟨X,sub,f.1.1,?_⟩
  intro a m
  obtain ⟨_,_,size,i,j,n,h,g⟩ := f.1.2 a m
  have step {v} : ExitVia H ∅ Finset.univ X a v → Shared H X a v := by
    rintro ⟨_,e,b,l,t,k⟩
    exact ⟨e,b,k.resolve_left (fun s => s.1.2),t,l⟩
  have land {b} : Landing H ∅ Finset.univ X a b → CloseTo H X a b := by
    rintro ⟨t,⟨e,r⟩|⟨v,_,e,l,d⟩⟩
    · exact ⟨r.resolve_left (fun k => k.2),t,.inl e⟩
    exact ⟨d.resolve_left (fun k => k.1.2),t,.inr ⟨v,e,l⟩⟩
  obtain ⟨b,c,l,p,q⟩ := f.2 a m
  exact ⟨size,⟨i,j,n,step h,step g⟩,⟨b,c,l,land p,land q⟩⟩

omit [Fintype W] in
/-- With no anchors we can allow every vertex as an intermediate
site in the escape argument. Only endpoints must survive. -/
theorem exterior_field [Finite W] (surf : Surface H) (side : Sides H) (sq : Square H)
    (wide : Broad H Y) (hole : ∃ w, w ∉ Y) (clear : ¬CrowdedOn H Y) : FieldOn H Y := by
  let _ := Fintype.ofFinite W
  by_contra fail
  have no : ¬∃ p, Holds H ∅ Y p := fun ⟨p,h⟩ => fail ⟨p,h.1⟩
  have link : Linked H ∅ := fun _ _ _ _ m => False.elim m
  obtain ⟨U,sub,_,⟨a,m,_⟩,hard⟩ := core surf.planar link
    (fun _ _ _ _ e => False.elim e) no
  have inside := bank_subset sub wide
  have single : Single H ∅ (bank H U) := by
    refine (loss_or_bank_fort surf.around side sq (Finset.subset_univ _) hard
      (fun i l => False.elim (l (Finset.mem_univ i)))
      (fun _ pin => False.elim pin.2)).resolve_right ?_
    rintro ⟨X,e,f⟩
    exact clear (f.empty (e.trans inside))
  obtain ⟨w,n⟩ := hole
  obtain ⟨_,j,y,e⟩ := wide.next n
  have seed : Reach H (bank H U) w := ⟨mt (@inside w) n,j,mt (@inside j) y,e⟩
  have apart : Apart H ∅ (bank H U) := fun _ _ r => False.elim r.2
  obtain ⟨_,p,_⟩ := first_risk surf.connected surf.around surf.twice apart single seed
    ⟨a,on_bank m,fun t => t⟩
  exact p.2

end Flood

end
end FourColor.Augment.Local.Port.Height
