import MettapediaFourColor.LocalPortExchangeOutward

/-!
# The exact obstruction to a single exceptional star
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace Star
variable {W A : Type} {G : SimpleGraph W} {p q s : W → A}
  {o a b c : A} {x y i j u v : W} {K : W → Prop}

theorem through (p' : ReflTransGen (Step G p o c b x y) i j) :
    ReflTransGen (Pass G p o c b (· = x)) i j := by
  induction p' with
  | refl => exact .refl
  | tail _ g ih => exact ih.tail g.pass

theorem Exits.path (e : Exits G p x y v u a b) (d : Fault G p o x y)
    (m : Driven G p o a b c (· = x) j) :
    Detour G p o b c x y v u ∨
    ∃ i, Beyond p o x y i ∧ Near G p b v i ∧
      ReflTransGen (Step G p o c b x y) i j := by
  obtain ⟨i,⟨n,k,t,h⟩,walk⟩ := m
  change k = x at t
  subst k
  have ci : Beyond p o x y i :=
    ⟨h.2.1,n,fun r => e.short (r ▸ h)⟩
  have hit := (e.near d ci.1 b).mp h
  induction walk with
  | refl => exact .inr ⟨i,ci,hit,.refl⟩
  | @tail j l _ f ih =>
    rcases ih with ok|⟨z,init,g,k⟩
    · exact .inl ok
    have mid := beyond_end init k
    by_cases w : l = y
    · subst l
      exact .inl ⟨z,j,init,g,k,.inr ((e.cross d mid.1).mp f.2.2)⟩
    exact .inr ⟨z,init,g,k.tail ⟨mid,⟨f.2.2.2.1,f.2.1,w⟩,f.2.2⟩⟩

theorem Exits.detour_iff (e : Exits G p x y v u a b) (d : Fault G p o x y)
    (xy : x ≠ y) :
    Barrier G p o a b c (· = x) y ↔ Detour G p o b c x y v u := by
  constructor
  · rintro ⟨j,f,k⟩
    rcases e.path d f with ok|⟨i,ci,first,path⟩
    · exact ok
    have cj := beyond_end ci path
    rcases k with l|⟨_,r,t,h⟩
    · exact (cj.2.2 l).elim
    change r = x at t
    subst r
    exact ⟨i,j,ci,first,path,.inl ((e.near d cj.1 c).mp h)⟩
  rintro ⟨i,j,ci,h,path,k⟩
  have cj := beyond_end ci path
  have f : Driven G p o a b c (· = x) j :=
    ⟨i,⟨ci.2.1,x,rfl,(e.near d ci.1 b).mpr h⟩,through path⟩
  rcases k with k|k
  · exact ⟨j,f,.inr ⟨cj.2.1,x,rfl,(e.near d cj.1 c).mpr k⟩⟩
  obtain ⟨z,out,t⟩ := f
  exact ⟨y,⟨z,out,t.tail ⟨cj.2.1,xy.symm,(e.cross d cj.1).mpr k⟩⟩,.inl rfl⟩

theorem Exits.repair (e : Exits G p x y v u a b) (d : Fault G p o x y)
    (xy : x ≠ y) (picks : Palette o a b c) :
    (∃ t q, Assign p o a b c (· = x) t ∧ t y = b ∧ Localized G p o b t q) ↔
      ¬Detour G p o b c x y v u := by
  rw [localized_iff (K := (· = x)) picks d rfl xy.symm,e.detour_iff d xy]

end Star

end
end FourColor.Augment.Local.Port.Vertex.Exchange
