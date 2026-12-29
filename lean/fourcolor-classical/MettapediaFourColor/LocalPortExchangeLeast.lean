import MettapediaFourColor.LocalPortExchangePatch

/-!
# Every change in the localized repair is compulsory for its requests
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace Star
variable {W A : Type} {G : SimpleGraph W} {p q s : W → A}
  {o a b c : A} {x y i j u v : W} {K : W → Prop}

theorem Localized.force (r : Localized G p o b s q) (m : ∀ i, p i = o → s i ≠ o)
    (u : Directly G p o b s i) : q i = b := by
  obtain ⟨k,j,h,e,t⟩ := u
  have n : p i ≠ o := fun u => m _ h (t.trans u)
  have f : q j = s j := (r.inside _ h).trans (ite_eq_right (fun g => k (t.symm.trans g)))
  exact (r.field _ n k).resolve_left fun a => r.proper e (f.trans (t.trans a.symm))

theorem Localized.back (r : Localized G p o b s q) (m : ∀ i, p i = o → s i ≠ o)
    (u : Behind G p o b s i) : q i = o := by
  obtain ⟨k,j,h,t⟩ := u
  exact (r.buffer _ k).resolve_left fun eq => r.proper h (eq.trans (r.force m t).symm)

theorem Localized.offer (r : Localized G p o b s q) (m : ∀ i, p i = o → s i ≠ o) :
    Offer G p o s := by
  refine ⟨m,?_,?_⟩
  · intro i j e l t g
    apply r.proper e
    rw [r.inside i l,r.inside j t,g]
  have ask {i j u v : W} (l : p i = o) (t : p j = o) (z : G.Adj i u) (w : G.Adj v j)
      (e : G.Adj u v) (k : p u = s i) (f : p v = s j) (eq : p u = b) : False := by
    have h : q i = o := (r.inside _ l).trans (ite_eq_left (k.symm.trans eq))
    by_cases g : p v = b
    · have r1 := (r.buffer _ eq).resolve_right (fun h' => r.proper z (h.trans h'.symm))
      have r2 : q j = o := (r.inside _ t).trans (ite_eq_left (f.symm.trans g))
      have r3 := (r.buffer _ g).resolve_right (fun h' => r.proper w (h'.trans r2.symm))
      exact r.proper e (r1.trans r3.symm)
    have r1 := r.back m (show Behind G p o b s u from ⟨eq,v,e,g,j,t,w.symm,f.symm⟩)
    exact r.proper z (h.trans r1.symm)
  rintro i j ⟨l,t,u,v,z,e,w,k,f⟩
  by_cases a : p u = b
  · exact ask l t z w e k f a
  by_cases d : p v = b
  · exact ask t l w.symm z.symm e.symm f k d
  exact r.proper e ((r.force m ⟨a,i,l,z,k.symm⟩).trans
    (r.force m ⟨d,j,t,w.symm,f.symm⟩).symm)

theorem Localized.needed (r : Localized G p o b s q) (m : ∀ i, p i = o → s i ≠ o)
    (bo : b ≠ o) (u : Support G p o b s i) : q i ≠ p i := by
  rcases u with h|h|h
  · rw [r.inside _ h.1,ite_eq_right h.2,h.1]
    exact m i h.1
  · rw [r.force m h]
    exact Ne.symm h.1
  rw [r.back m h,h.1]
  exact Ne.symm bo

theorem changes (r : Offer G p o s) (bo : b ≠ o) (ground : Ground G p o) :
    patch G p o b s i ≠ p i ↔ Support G p o b s i :=
  ⟨fun e => Classical.byContradiction fun k => e (fixed k),
    (localize r bo ground).needed r.moves bo⟩

theorem Support.mono {t : W → A}
    (act : ∀ i, Active p o b s i → t i = s i)
    (h : Support G p o b s i) : Support G p o b t i := by
  have up : ∀ j, Directly G p o b s j → Directly G p o b t j := by
    rintro j ⟨n,k,r,e,g⟩
    exact ⟨n,k,r,e,(act _ ⟨r,fun d => n (g.symm.trans d)⟩).trans g⟩
  rcases h with d|d|⟨a,j,k,f⟩
  · exact .inl ⟨d.1,fun e => d.2 ((act _ d).symm.trans e)⟩
  · exact .inr (.inl (up _ d))
  exact .inr (.inr ⟨a,j,k,up _ f⟩)

end Star

end
end FourColor.Augment.Local.Port.Vertex.Exchange
