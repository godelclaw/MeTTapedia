import MettapediaFourColor.LocalPortFloodCrowded

/-!
# A distant obstruction yields both kinds of multiplicity
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable {S : Set W} {U Y X : Finset W} {a b d v i j w : W}

variable [H.LocallyFinite]

theorem Fort.crowded (f : Fort H S Y X)
    (sites : ∀ a, Pin S Y a → Border H Y a)
    (far : ∀ a ∈ Y, Border H Y a → ∀ b, H.Adj b a → H.degree b ≤ 6) :
    CrowdedHigh H := by
  refine ⟨X,f.1.1,?_⟩
  intro a m
  obtain ⟨_,_,size,i,j,n,h,g⟩ := f.1.2 a m
  have off (b) (l : Pin S Y b) (e : H.Adj a b) : False :=
    Nat.not_lt_of_ge (far _ l.1 (sites b l) a e) size
  have step {v} : ExitVia H S Y X a v → Shared H X a v := by
    rintro ⟨r,e,b,l,t,⟨k,d|d⟩|k⟩
    · exact (off _ k d).elim
    · exact (Nat.not_lt_of_ge (far _ r d a e) size).elim
    exact ⟨e,b,k,t,l⟩
  have land {b} : Landing H S Y X a b → CloseTo H X a b := by
    rintro ⟨t,⟨e,r⟩|⟨v,s,e,l,d⟩⟩
    · exact ⟨r.resolve_left (fun k => off _ k e),t,.inl e⟩
    exact ⟨d.resolve_left (fun k => Nat.not_lt_of_ge (far _ s k.2 a e) size),
      t,.inr ⟨v,e,l⟩⟩
  obtain ⟨b,c,l,p,q⟩ := f.2 a m
  exact ⟨size,⟨i,j,n,step h,step g⟩,⟨b,c,l,land p,land q⟩⟩

open FourColor.Augment.Local.Port.Wheel

omit [H.LocallyFinite] in
theorem broad_wheel [Fintype W] (dual : Twice H) (d : H.Dart) :
    Broad H (Ports (Wheel.core H d.fst)) := by
  intro i x
  have t : i ∈ Wheel.core H d.fst := not_not.mp (mt port_iff.mpr x)
  have out (j) (m : j ∈ Wheel.core H d.fst) : j ∉ Ports (Wheel.core H d.fst) :=
    fun r => port_iff.mp r m
  rcases t with eq|e
  · subst i
    obtain ⟨v,_,_,uv,vw,_⟩ := dual d.adj
    exact ⟨x,_,out _ (.inr d.adj),d.adj,v,out _ (.inr uv),uv.ne.symm,vw.ne.symm,.inl uv⟩
  obtain ⟨v,_,_,uv,vw,_⟩ := dual e
  exact ⟨x,_,out _ (.inl rfl),e.symm,v,out _ (.inr uv),vw.ne.symm,uv.ne.symm,.inr uv⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
