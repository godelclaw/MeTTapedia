import MettapediaFourColor.LocalPortMixedFanTurn

/-!
# A three-exchange law for an arbitrarily mixed fan
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Paired.Stride.Mixed
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {W : Type} {G E : SimpleGraph W} {p q : W → Ink}
  {l a r m h : W} {s : List (Tile W)} {t : Tile W}

variable {P : Palette}

local notation "I" => (Hole h (t::s))
local notation "J" => (erase G I)

theorem first_change (p : W → Ink) (s : List (Tile W)) (x : Ink) :
    (∀ i ∈ s, p i.x = x) ∨ ∃ pre k post, s = pre ++ k::post ∧
      (∀ i ∈ pre, p i.x = x) ∧ p k.x ≠ x := by
  induction s with
  | nil => simp
  | cons y s ih =>
    by_cases e : p y.x = x
    · rcases ih with ok|⟨pre,k,post,rfl,lead,breaks⟩
      · exact .inl (by simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨e,ok⟩)
      exact .inr ⟨y::pre,k,post,rfl,
        by simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨e,lead⟩,breaks⟩
    exact .inr ⟨[],y,s,rfl,by simp,e⟩

theorem Cap.constant (c : Cap G h l a t s r m) (ok : Vertex.Proper J p)
    (b : Stripe p l a t s r m) : Done G h (t::s) p 3 := by
  obtain ⟨_,_,step,proper,agree,all,_⟩ := choose_turn c.layout ok
    (shield c.layout c.first c.mid c.even b.la b.lx b.lm b.ax b.am b.mx b.posts)
    b.lr b.la b.lx b.lm b.ax b.am b.mx b.posts b.sides
  exact .exchange step (.finish proper agree all)

theorem Palette.exhaust (P : Palette) {c : Ink}
    (l : c ≠ P.l) (a : c ≠ P.a) (x : c ≠ P.x) : c = P.y :=
  (show ∀ l a x y c : Ink, l ≠ a → l ≠ x → l ≠ y → a ≠ x → a ≠ y → x ≠ y →
    c ≠ l → c ≠ a → c ≠ x → c = y by decide +kernel)
    _ _ _ _ _ P.la P.lx P.ly P.ax P.ay P.xy l a x

/-- All posts have a common colour available at the hub. If the first
side differs from the middle, three individual exchanges suffice, with
no restrictions on the other side colours. -/
theorem Cap.mixed (c : Cap G h l a t s r m) (lan : Lane G h t.v t.h s)
    (ok : Vertex.Proper J p) (posts : ∀ i ∈ t::s, p i.h = p a)
    (ar : p a ≠ p r) (am : p a ≠ p m) (xm : p t.x ≠ p m) :
    Done G h (t::s) p 3 := by
  have la := ok (show (J).Adj l a from ⟨c.layout.left,c.layout.post,c.start⟩)
  have lm := ok (show (J).Adj l m from ⟨c.layout.left,c.layout.middle,c.middle⟩)
  have sides (i) (mi : i ∈ t::s) : p i.x ≠ p a :=
    (posts _ mi) ▸ ok (c.edge i mi)
  by_cases pass : Pass (p l) (((t::s).map (read p)).map (bar (p a))) (p r)
  · refine restore c.layout ok la.symm ar am ⟨_,at_posts ?_ (construct pass)⟩
    intro g mg
    obtain ⟨i,u,rfl⟩ := List.mem_map.mp mg
    exact posts i u
  have lr : p l = p r := Classical.byContradiction fun e => pass (.inl e)
  have off (i) (mi : i ∈ t::s) : p i.x ≠ p l := fun e => pass
    (.inr ⟨bar (p a) (read p i),List.mem_map_of_mem (List.mem_map_of_mem mi),.inr e.symm⟩)
  let D : Palette := ⟨p l,p a,p t.x,p m,la,(off _ (.head _)).symm,lm,
    (sides _ (.head _)).symm,am,xm⟩
  rcases first_change p s (p t.x) with all|⟨pre,k,post,rfl,lead,change⟩
  · exact c.constant ok ⟨lr,D.la,D.lx,D.ly,D.ax,D.ay,D.xy.symm,posts,all⟩
  have mem : k ∈ t::(pre ++ k::post) := .tail _ (List.mem_append_right _ (.head _))
  have b : Border D p l t (pre ++ k::post) r m :=
    ⟨rfl,lr.symm,.inr rfl,rfl,posts⟩
  exact c.different lan b ok rfl rfl lead (D.exhaust (off _ mem) (sides _ mem) change)

end
end FourColor.Augment.Local.Port.Dual.Moment.Paired.Stride.Mixed
