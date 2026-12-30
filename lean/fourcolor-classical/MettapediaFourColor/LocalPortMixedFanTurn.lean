import MettapediaFourColor.LocalPortMixedFanLater

/-!
# A switch ending at the first contrasting side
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

variable {P : Palette} {pre post : List (Tile W)} {k : Tile W}

local notation "S" => (pre ++ k::post)
local notation "I" => (Hole h (t::S))
local notation "J" => (erase G I)

/-- The suffix may have arbitrarily many changes of colour. -/
theorem Cap.arc (c : Cap G h l a t S r m)
    (lan : Lane G h t.v t.h S) (b : Border P p l t S r m)
    (ok : Vertex.Proper J p) (changed : p a = P.y)
    (lead : ∀ i ∈ pre, p i.x = P.x) (turn : p k.x = P.y)
    (safe : ¬ (Vertex.chains J p (P.a + P.x)).Reachable t.x m) :
    Done G h (t::S) p 2 := by
  by_cases join : Joined J p P l r k.x
  · obtain ⟨run,u,v,fv,pv,e,disk,lane⟩ := c.run lan b lead
    have later := c.later b turn join fv pv e disk lane
    let f := Vertex.flip J p (P.a + P.x) t.x
    have stay (i) (i₁ : P.a ≠ p i) (i₂ : P.x ≠ p i) : f i = p i := by
      dsimp [f]
      rw [add_comm]
      exact outside b.start i₂ i₁
    have left : f l = P.l := by
      rw [stay _ (by rw [b.left]; exact P.la.symm) (by rw [b.left]; exact P.lx.symm),b.left]
    have right : f r = P.l := by
      rw [stay _ (by rw [b.right]; exact P.la.symm) (by rw [b.right]; exact P.lx.symm),b.right]
    have firstPost : f a = P.y := by
      rw [stay _ (by rw [changed]; exact P.ay) (by rw [changed]; exact P.xy),changed]
    have mid : f m = p m := ite_eq_right safe
    have side : f k.x = P.y := by
      rw [stay _ (by rw [turn]; exact P.ay) (by rw [turn]; exact P.xy),turn]
    have posts (i) (mi : i ∈ k::post) : f i.h = P.a :=
      (ite_eq_right (later _ mi)).trans (b.posts _ (.tail _ (List.mem_append_right _ mi)))
    have front (i) (mi : i ∈ t::pre) : read f i = (P.a, P.x) := by
      have xi : p i.x = P.x := by
        rcases List.mem_cons.mp mi with rfl|e
        · exact b.start
        exact lead _ e
      have hi : p i.h = P.a := by
        apply b.posts
        rcases List.mem_cons.mp mi with rfl|e
        · exact .head _
        exact .tail _ (List.mem_append_left _ e)
      obtain ⟨ex,eh⟩ := run i mi
      apply Prod.ext
      · change f i.x = P.a
        rw [show f i.x = p i.x + (P.a + P.x) from ite_eq_left ex,xi]
        exact (show ∀ x y : Ink, y+(x+y) = x by decide +kernel) _ _
      change f i.h = P.x
      rw [show f i.h = p i.h + (P.a + P.x) from ite_eq_left eh,hi]
      exact (show ∀ x y : Ink, x+(x+y) = y by decide +kernel) _ _
    refine .exchange ⟨_,nz P.ax,t.x,rfl⟩
      (restore (p := f) c.layout (Vertex.flip_proper ok) (by rw [left]; exact P.la.symm)
        (by rw [right]; exact P.la.symm) (by rw [mid]; exact b.avoid) ?_)
    have atTurn : read f k = (P.y, P.a) := Prod.ext side (posts k (.head _))
    rw [left,right,firstPost,List.map_cons,List.map_append,List.map_cons,
      front _ (.head _),atTurn]
    refine after_prefix P _ _ ?_ (read_posts fun i h => posts i (.tail _ h))
    intro g mg
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mg
    exact front i (.tail _ hi)
  exact c.free b ok changed k (List.mem_append_right _ (.head _)) turn join

theorem Cap.different (c : Cap G h l a t S r m)
    (lan : Lane G h t.v t.h S) (b : Border P p l t S r m)
    (ok : Vertex.Proper J p) (post0 : p a = P.a) (middle : p m = P.y)
    (lead : ∀ i ∈ pre, p i.x = P.x) (turn : p k.x = P.y) :
    Done G h (t::S) p 3 := by
  by_cases join : (Vertex.chains J p (P.l + P.x)).Reachable l t.x
  · obtain ⟨q,step,good,z,pivot,eq,side⟩ := c.change_post b ok (.inl post0) join
    have first : q a = P.y := by
      rw [pivot,post0]
      exact (show ∀ x y : Ink, x+(x+y) = y by decide +kernel) _ _
    have mid : q m = P.y := eq.trans middle
    refine .exchange step (c.arc lan z good first (fun i mi =>
      (side _ (.tail _ (List.mem_append_left _ mi))).trans (lead i mi))
      ((side _ (.tail _ (List.mem_append_right _ (.head _)))).trans turn) ?_)
    intro hit
    have back := Vertex.two_colours hit
    rw [z.start,mid,show P.x + (P.a+P.x) = P.a from
      (show ∀ x y : Ink, y+(x+y) = x by decide +kernel) _ _] at back
    exact back.elim P.xy.symm P.ay.symm
  have ne : p l + p t.x ≠ 0 := by rw [b.left,b.start]; exact nz P.lx
  rw [← b.left,← b.start] at join
  obtain ⟨q,stay,proper,_⟩ := unlinked c.layout ok (by rw [b.left,post0]; exact P.la)
    (by rw [post0,b.start]; exact P.ax) (by rw [post0,b.right]; exact P.la.symm)
    (by rw [post0]; exact b.avoid) (fun i u => (b.posts i u).trans post0.symm) join
  exact .exchange ⟨_,ne,l,rfl⟩ (.finish (Vertex.flip_proper ok) stay proper)

end
end FourColor.Augment.Local.Port.Dual.Moment.Paired.Stride.Mixed
