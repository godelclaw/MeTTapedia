import MettapediaFourColor.LocalCapReturn

/-!
# Keeping one exterior while changing the initial spoke

The two cycles bearing the mark contain all alternative spokes.
Off these cycles we keep the chosen partner, including every phase
of every exterior cycle. On the cycles we take the partner at the new
spoke. The two restrictions fit without changing the exterior.
-/
namespace FourColor.Augment.Local.Cap
open SimpleGraph Mettapedia.GraphTheory.FourColor Belt
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G F H K A : SimpleGraph V} {x y i j u v : V}

def paste (H K : SimpleGraph V) (P : V → Prop) : SimpleGraph V where
  Adj a b := (P a ∧ P b ∧ K.Adj a b) ∨ (¬P a ∧ ¬P b ∧ H.Adj a b)
  symm := by
    constructor
    rintro a b (⟨l,r,h⟩|⟨l,r,h⟩)
    · exact .inl ⟨r,l,h.symm⟩
    exact .inr ⟨r,l,h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun t => t.2.2.ne rfl) (fun t => t.2.2.ne rfl)⟩

theorem paste_partner (p : Partner G F H x y) (q : Partner G F K i j)
    {P : V → Prop} (l : P x) (r : P y) (a : P i) (b : P j)
    (closed : ∀ u v, P u → (G \ F).Adj u v → H.Adj u v ∨ K.Adj u v → P v) :
    Partner G F (paste H K P) i j := by
  refine ⟨p.first,⟨⟨?_,?_⟩,?_⟩,q.edge,?_⟩
  · intro u v e
    exact e.elim (fun t => q.second.sub t.2.2) (fun t => p.second.sub t.2.2)
  · rintro u v w (⟨h,_,c⟩|⟨h,_,c⟩) (⟨k,_,d⟩|⟨k,_,d⟩)
    · exact q.second.unique c d
    · exact (k h).elim
    · exact (h k).elim
    exact p.second.unique c d
  · intro u
    by_cases t : P u
    · obtain ⟨v,e⟩ := q.second.hit u
      refine ⟨v,.inl ⟨t,?_,e⟩⟩
      by_cases f : F.Adj u v
      · rcases Sym2.eq_iff.mp ((q.shared u v).mp ⟨f,e⟩) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact b
        exact a
      exact closed u v t ⟨q.second.sub e,f⟩ (.inr e)
    obtain ⟨v,e⟩ := p.second.hit u
    have nf : ¬F.Adj u v := fun f =>
      (p.off_other f (fun h => t (h.symm ▸ l)) (fun h => t (h.symm ▸ r))).2 e
    exact ⟨v,.inr ⟨t,fun z =>
      t (closed v u z ⟨p.second.sub e.symm,fun h => nf h.symm⟩ (.inl e.symm)),e⟩⟩
  intro u v
  constructor
  · rintro ⟨f,⟨_,_,e⟩|⟨t,_,e⟩⟩
    · exact (q.shared _ _).mp ⟨f,e⟩
    exact ((p.off_other f (fun h => t (h.symm ▸ l)) (fun h => t (h.symm ▸ r))).2 e).elim
  intro t
  rcases Sym2.eq_iff.mp t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨q.mark.1,.inl ⟨a,b,q.mark.2⟩⟩
  exact ⟨q.mark.1.symm,.inl ⟨b,a,q.mark.2.symm⟩⟩

/-- All usable connections of the fixed exterior. Intersections with
the marked cycles may use unmarked F-edges only. -/
def exterior (G F H : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj a b := (G \ H).Adj a b ∧ ¬ Site G F a b ∧
    (F.Adj a b ∨ (¬ either G F x y a ∧ ¬ either G F x y b))
  symm := by
    constructor
    rintro a b ⟨h,n,f|⟨u,v⟩⟩
    · exact ⟨h.symm,fun t => n ⟨_,t.choose_spec.rev⟩,.inl f.symm⟩
    exact ⟨h.symm,fun t => n ⟨_,t.choose_spec.rev⟩,.inr ⟨v,u⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

/-- Simultaneous preservation for the entire graph, hence for any
number of previously determined paths. -/
theorem retain [Finite V] (p : Partner G F H x y)
    (apart : ¬(G \ F).Reachable x y) (m : Site G F i j) :
    ∃ K, Partner G F K i j ∧ exterior G F H x y ≤ G \ K := by
  obtain ⟨K,q⟩ := m
  have ends : either G F x y i ∧ either G F x y j := by
    rcases (p.link apart q).2 with ⟨u,v⟩|⟨u,v⟩
    · exact ⟨.inl u,.inr v⟩
    exact ⟨.inr v,.inl u⟩
  have cl (a b) (t : either G F x y a) (e : (G \ F).Adj a b) : either G F x y b :=
    t.imp (fun h => h.trans e.reachable) (fun h => h.trans e.reachable)
  have w := paste_partner p q (.inl (.refl _)) (.inr (.refl _)) ends.1 ends.2
    (fun u v t e _ => cl u v t e)
  refine ⟨_,w,?_⟩
  intro u v t
  refine ⟨t.1.1,?_⟩
  rintro (⟨a,_,h⟩|⟨_,_,h⟩)
  · have f := t.2.2.resolve_right fun k => k.1 a
    apply t.2.1
    rcases Sym2.eq_iff.mp ((q.shared _ _).mp ⟨f,h⟩) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,q⟩
    exact ⟨_,q.rev⟩
  exact t.1.2 h

end
end FourColor.Augment.Local.Cap
