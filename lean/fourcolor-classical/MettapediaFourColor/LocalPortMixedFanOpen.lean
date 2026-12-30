import MettapediaFourColor.LocalPortMixedFanCorner

/-!
# A side which reaches neither terminal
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

theorem read_posts {ts : List (Tile W)} (posts : ∀ i ∈ ts, p i.h = P.a) :
    ∀ v ∈ ts.map (read p), v.2 = P.a := by
  intro v m
  obtain ⟨i,u,rfl⟩ := List.mem_map.mp m
  exact posts _ u

theorem Cap.break_start (c : Cap G h l a t s r m) (b : Border P p l t s r m)
    (ok : Vertex.Proper J p) (post : p a = P.y)
    (miss : ¬ (Vertex.chains J p (P.l + P.x)).Reachable l t.x) :
    Done G h (t::s) p 1 := by
  let f := Vertex.flip J p (P.l + P.x) t.x
  have left : f l = P.l := (ite_eq_right (fun e => miss e.symm)).trans b.left
  have start : f t.x = P.l := by
    dsimp [f]
    rw [add_comm]
    exact take_root t.x b.start _
  have stay (i) (x : P.l ≠ p i) (y : P.x ≠ p i) : f i = p i := by
    dsimp [f]
    rw [add_comm]
    exact outside b.start y x
  have middle : P.a ≠ f m := by
    rcases b.mid with e|e
    · rcases keep_pair (G := J) (i := t.x) (y := P.x) (x := P.l) (p := p) (j := m)
        (.inr e) with z|z
      · rw [show f m = P.l from z]; exact P.la.symm
      rw [show f m = P.x from z]; exact P.ax
    rw [stay _ (by rw [e]; exact P.ly) (by rw [e]; exact P.xy),e]
    exact P.ay
  have right : f r = P.l ∨ f r = P.x := keep_pair (.inl b.right)
  have posts (i) (u : i ∈ t::s) : f i.h = P.a := by
    rw [stay _ (by rw [b.posts i u]; exact P.la) (by rw [b.posts i u]; exact P.ax.symm),
      b.posts i u]
  have front : f a = P.y := by
    rw [stay _ (by rw [post]; exact P.ly) (by rw [post]; exact P.xy),post]
  refine .exchange ⟨_,nz P.lx,t.x,rfl⟩
    (restore (p := f) c.layout (Vertex.flip_proper ok) (by rw [left]; exact P.la.symm)
      ?_ middle ?_)
  · rcases right with e|e
    · rw [e]; exact P.la.symm
    rw [e]; exact P.ax
  simp only [List.map_cons,show read f t = (P.l,P.a) from Prod.ext start (posts t (.head _)),
    left,front]
  refine first_pin (read_posts fun i u => posts i (.tail _ u)) ?_
  rcases right with e|e
  · rw [e]; exact P.ly.symm
  rw [e]; exact P.xy.symm

/-- After one of the later sides takes the common terminal colour,
repeat the first connectivity test on this new field. -/
theorem Cap.hit (c : Cap G h l a t s r m) (b : Border P p l t s r m)
    (ok : Vertex.Proper J p) (post : p a = P.y)
    (found : ∃ i ∈ s, p i.x = P.l) : Done G h (t::s) p 1 := by
  by_cases join : (Vertex.chains J p (P.l + P.x)).Reachable l t.x
  · obtain ⟨q,step,good,e,pivot,_,side⟩ := c.change_post b ok (.inr post) join
    have qa : q a = P.a := by
      rw [pivot,post]
      exact (show ∀ x y : Ink, y+(x+y) = x by decide +kernel) _ _
    refine .exchange step (restore c.layout good (by rw [e.left]; exact P.la.symm)
      (by rw [e.right]; exact P.la.symm) e.avoid ?_)
    rw [qa]
    obtain ⟨i,u,z⟩ := found
    refine match_side (read_posts e.posts) ⟨read q i,List.mem_map_of_mem (.tail _ u),?_⟩
    exact e.left.trans ((side i (.tail _ u)).trans z).symm
  exact c.break_start b ok post join

def Joined (E : SimpleGraph W) (p : W → Ink) (P : Palette) (l r i : W) :=
  (Vertex.chains E p (P.l + P.y)).Reachable i l ∨
    (Vertex.chains E p (P.l + P.y)).Reachable i r

theorem Cap.free (c : Cap G h l a t s r m) (b : Border P p l t s r m)
    (ok : Vertex.Proper J p) (post : p a = P.y)
    (i : Tile W) (u : i ∈ s) (side : p i.x = P.y)
    (miss : ¬ Joined J p P l r i.x) : Done G h (t::s) p 2 := by
  let f := Vertex.flip J p (P.l + P.y) i.x
  have fixed (v) (link : (Vertex.chains J p (P.l + P.y)).Reachable l v) : f v = p v :=
    ite_eq_right fun e => miss (.inl (e.trans link.symm))
  have stay (v) (x : P.l ≠ p v) (y : P.y ≠ p v) : f v = p v := by
    dsimp [f]
    rw [add_comm]
    exact outside side y x
  have moved : f i.x = P.l := by
    dsimp [f]
    rw [add_comm]
    exact take_root i.x side _
  have fa : f a = P.y := (fixed _ (SimpleGraph.Adj.reachable
    (show (Vertex.chains J p (P.l + P.y)).Adj l a from
      ⟨⟨c.layout.left,c.layout.post,c.start⟩,by rw [b.left,post]⟩))).trans post
  refine .exchange ⟨_,nz P.ly,i.x,rfl⟩ (c.hit (p := f) ⟨(fixed _ .rfl).trans b.left,
    (ite_eq_right fun e => miss (.inr e)).trans b.right,?_,?_,?_⟩
      (Vertex.flip_proper ok) fa ⟨i,u,moved⟩)
  · rcases b.mid with e|e
    · left
      rw [stay _ (by rw [e]; exact P.lx) (by rw [e]; exact P.xy.symm),e]
    exact .inr ((fixed _ (SimpleGraph.Adj.reachable
      (show (Vertex.chains J p (P.l + P.y)).Adj l m from
        ⟨⟨c.layout.left,c.layout.middle,c.middle⟩,by rw [b.left,e]⟩))).trans e)
  · rw [stay _ (by rw [b.start]; exact P.lx) (by rw [b.start]; exact P.xy.symm),b.start]
  intro j v
  rw [stay _ (by rw [b.posts j v]; exact P.la) (by rw [b.posts j v]; exact P.ay.symm),
    b.posts j v]

end
end FourColor.Augment.Local.Port.Dual.Moment.Paired.Stride.Mixed
