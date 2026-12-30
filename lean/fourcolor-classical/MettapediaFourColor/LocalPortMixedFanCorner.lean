import MettapediaFourColor.LocalPortMixedFanSeal

/-!
# Exchanging the first post with the rest of the boundary fixed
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

theorem Cap.wall (c : Cap G h l a t s r m)
    (left : p l = P.l) (post : p a = P.a ∨ p a = P.y)
    (join : (Vertex.chains J p (P.l + P.x)).Reachable l t.x) :
    ∀ j, j = m ∨ j = r ∨ (∃ i ∈ t::s, j = i.h ∨ j = i.x) →
      Vertex.flip J p (P.a + P.y) a j = p j := by
  let f (z) := if I z then P.a else p z
  have keep : Agrees I p f := fun _ hz => ite_eq_right hz
  have hu : I t.u := .inr (.head _)
  have past := extend_path hu keep join
  have col : bit (P.l + P.x) (f a) = bit (P.l + P.x) P.a := by
    rw [keep a c.layout.post,P.first_axis]
    rcases post with u|u
    · rw [u]
    rw [u]
    exact together.symm
  have diff : bit (P.l + P.x) (f l) ≠ bit (P.l + P.x) (f a) := by
    rw [col,keep _ c.layout.left,left]
    exact different P.lx P.la P.ax.symm
  obtain ⟨b,k,e⟩ := barrier c.first diff
  have avoid := (e (k.follow past)).2
  have nh : h ≠ t.u := fun u => c.layout.fresh (u.symm ▸ List.Mem.head _)
  have hh : f h = P.a := ite_eq_left (.inl rfl)
  intro j hj
  refine ite_eq_right ?_
  intro hit
  rw [← P.first_axis] at hit
  have walk := extend_path hu keep hit
  have colj := (reach_bit walk).symm.trans col
  apply avoid
  refine (k.follow walk).trans ?_
  rcases hj with rfl|rfl|⟨i,mi,v⟩
  · exact k ⟨contact c.layout.middle,nh,c.mid.symm⟩ (hh.symm ▸ colj)
  · exact k ⟨contact c.layout.right,nh,c.right.symm⟩ (hh.symm ▸ colj)
  have mv := (member mi).2
  have ne : i.v ≠ t.u := by
    intro eq
    have nd := c.layout.simple
    simp only [sites,List.nodup_cons,List.mem_cons,not_or] at nd
    rcases List.mem_cons.mp mi with rfl|u
    · exact nd.1.1 eq.symm
    exact nd.1.2 (eq ▸ (member u).2)
  have fv : f i.v = P.a := ite_eq_left (.inr mv)
  have path : b i.v = b h :=
    k ⟨ne,nh,(c.even i mi).1.symm⟩ (by rw [fv,hh])
  refine Eq.trans ?_ path
  rcases v with rfl|rfl
  · exact k ⟨contact (c.layout.rim i mi).2,ne,(c.even i mi).2.symm⟩ (by rw [fv]; exact colj)
  · exact k ⟨contact (c.layout.rim i mi).1,ne,(c.touch i mi).symm⟩ (by rw [fv]; exact colj)

structure Border (P : Palette) (p : W → Ink) (l : W) (t : Tile W)
    (s : List (Tile W)) (r m : W) : Prop where
  left : p l = P.l
  right : p r = P.l
  mid : p m = P.x ∨ p m = P.y
  start : p t.x = P.x
  posts : ∀ i ∈ t::s, p i.h = P.a

theorem Border.avoid (b : Border P p l t s r m) : P.a ≠ p m := by
  rcases b.mid with e|e
  · rw [e]; exact P.ax
  rw [e]; exact P.ay

theorem Cap.change_post (c : Cap G h l a t s r m) (b : Border P p l t s r m)
    (ok : Vertex.Proper J p) (post : p a = P.a ∨ p a = P.y)
    (join : (Vertex.chains J p (P.l + P.x)).Reachable l t.x) :
    ∃ q, Vertex.Step J p q ∧ Vertex.Proper J q ∧ Border P q l t s r m ∧
      q a = p a + (P.a + P.y) ∧ q m = p m ∧ (∀ i ∈ t::s, q i.x = p i.x) := by
  let f := Vertex.flip J p (P.a + P.y) a
  have fix := c.wall b.left post join
  have left : f l = P.l := by
    rcases post with u|u
    · exact (outside u (by rw [b.left]; exact P.la.symm)
        (by rw [b.left]; exact P.ly.symm)).trans b.left
    dsimp [f]
    rw [add_comm]
    exact (outside u (by rw [b.left]; exact P.ly.symm)
        (by rw [b.left]; exact P.la.symm)).trans b.left
  have side (i) (mi : i ∈ t::s) : f i.x = p i.x := fix _ (.inr (.inr ⟨i,mi,.inr rfl⟩))
  refine ⟨f,⟨_,nz P.ay,a,rfl⟩,Vertex.flip_proper ok,⟨left,
    (fix _ (.inr (.inl rfl))).trans b.right,?_,(side _ (.head _)).trans b.start,?_⟩,?_,
    fix _ (.inl rfl),side⟩
  · dsimp [f]
    rw [fix _ (.inl rfl)]
    exact b.mid
  · exact fun i mi => (fix _ (.inr (.inr ⟨i,mi,.inl rfl⟩))).trans (b.posts _ mi)
  exact ite_eq_left (SimpleGraph.Reachable.refl _)

end
end FourColor.Augment.Local.Port.Dual.Moment.Paired.Stride.Mixed
