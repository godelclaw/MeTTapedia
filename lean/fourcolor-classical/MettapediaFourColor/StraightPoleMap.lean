import MettapediaFourColor.StraightPoleClear

/-!
# Transport separation of large pairs along a graph map
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable {U : Type} {K : SimpleGraph U} [K.LocallyFinite] (f : K →g G)
    (inj : Function.Injective f) (deg : ∀ a, K.degree a ≤ G.degree (f a))

include inj deg

theorem partner_map {a b : U} (h : PartnerOf K a b) : PartnerOf G (f a) (f b) := by
  obtain ⟨ne,d,t,s⟩ := h
  exact ⟨fun e => ne (inj e),d.trans (deg b),t.map f,by simpa using s⟩

theorem paired_map (h : PairedOnly G) : PairedOnly K := by
  rintro a d ⟨b,c,u,v,bc⟩
  exact h _ (d.trans (deg a))
    ⟨_,_,partner_map f inj deg u,partner_map f inj deg v,fun e => bc (inj e)⟩

end
end FourColor.Augment.Local.Straight.Surround
