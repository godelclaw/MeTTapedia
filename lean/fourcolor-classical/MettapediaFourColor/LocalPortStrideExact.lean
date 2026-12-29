import MettapediaFourColor.LocalPortStrideRead

/-!
# A successful component has to split a boundary class

Omit the middle vertex. The remaining rim contacts already force
the obstruction. If the exchange acts there as a single permutation
of the palette, undo that permutation on the restored graph.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Paired.Stride
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Packs (spare avoids)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

section

variable {W : Type} {G : SimpleGraph W} {p q : W → Ink}
  {l a r m h : W} {s : List (Tile W)} {t : Tile W} {i : W} {d : Ink}

def Contact (l a : W) (s : List (Tile W)) (r y : W) :=
  y = l ∨ y = r ∨ y = a ∨ ∃ u ∈ s, y = u.h ∨ y = u.x

def Split (G : SimpleGraph W) (p : W → Ink) (C : W → Prop) (i : W) (d : Ink) :=
  ∃ x y, C x ∧ C y ∧ bit d (p i) = bit d (p y) ∧
    (Vertex.chains G p d).Reachable i x ∧ ¬(Vertex.chains G p d).Reachable i y

theorem reach_bit {x y : W} (e : (Vertex.chains G p d).Reachable x y) :
    bit d (p x) = bit d (p y) := by
  rcases Vertex.two_colours e with f|f
  · rw [f]
  rw [f,same_bit]

local notation "I" => (Hole h (t::s))
local notation "J" => (erase G I)
local notation "C" => (Contact l a (t::s) r)

/-- An unchanged contact word is already impossible on the smaller
strip graph obtained by omitting the hub. -/
theorem incompatible (b : Stripe p l a t s r m) (edges : Edges G l a (t::s) r)
    (start : G.Adj l a) (agree : ∀ x, C x → q x = p x)
    (ok : Vertex.Proper G q) : False := by
  have nz : p l + p a ≠ 0 :=
    (show ∀ x y : Ink, x ≠ y → x+y ≠ 0 by decide +kernel) _ _ b.la
  have low : bit (p l + p a) (p l) = bit (p l + p a) (p a) :=
    (show ∀ x y : Ink, bit (x+y) x = bit (x+y) y by decide +kernel) _ _
  refine edges.impossible nz (b := bit (p l + p a) (p l))
    (by rw [agree _ (.inl rfl)]) (by rw [agree _ (.inr (.inr (.inl rfl))),low])
    ?_ (by rw [agree _ (.inr (.inl rfl)),b.lr]) (ok start) ok
  intro u e
  have side : p u.x = p t.x := by
    rcases List.mem_cons.mp e with rfl|e
    · rfl
    exact b.sides _ e
  rw [agree _ (.inr (.inr (.inr ⟨u,e,.inr rfl⟩))),
    agree _ (.inr (.inr (.inr ⟨u,e,.inl rfl⟩))),side,b.posts _ e]
  exact ⟨third _ _ _ _ nz low b.la b.lx b.ax,low.symm⟩

theorem splits (layout : Layout G h l a (t::s) r m) (b : Stripe p l a t s r m)
    (edges : Edges G l a (t::s) r) (start : G.Adj l a)
    (success : Escapes G h (t::s) p d i) : Split J p C i d := by
  have out (y) (u : C y) : ¬ I y := by
    rcases u with rfl|rfl|rfl|⟨j,e,rfl|rfl⟩
    exacts [layout.left,layout.right,layout.post,(layout.rim j e).2,(layout.rim j e).1]
  obtain ⟨w,agree,proper⟩ := success
  by_contra no
  by_cases touch : ∃ x, C x ∧ (Vertex.chains J p d).Reachable i x
  · obtain ⟨x,cx,path⟩ := touch
    let flip (u : Ink) := if bit d (p i) = bit d u then u+d else u
    have inverse (u) : flip (flip u) = u := by
      unfold flip
      by_cases eq : bit d (p i) = bit d u
      · rw [ite_eq_left eq,same_bit,ite_eq_left eq]
        exact (show ∀ u d : Ink, u+d+d = u by decide +kernel) _ _
      rw [ite_eq_right eq,ite_eq_right eq]
    refine incompatible (q := flip ∘ w) b edges start ?_ ?_
    · intro y cy
      have iff : (Vertex.chains J p d).Reachable i y ↔ bit d (p i) = bit d (p y) :=
        ⟨reach_bit,fun e => Classical.byContradiction fun f => no ⟨x,y,cx,cy,e,path,f⟩⟩
      rw [Function.comp_apply,agree y (out y cy),Vertex.flip,if_congr iff rfl rfl]
      exact inverse (p y)
    intro x y e eq
    exact proper e ((inverse _).symm.trans ((congrArg flip eq).trans (inverse _)))
  refine incompatible b edges start ?_ proper
  intro y cy
  rw [agree y (out y cy)]
  exact ite_eq_right (fun k => touch ⟨y,cy,k⟩)

end

/-!
## Changing the pairing at the first differing post

Before the change the second petal carries the terminal colour.
Afterwards the first petal carries it. In the changing column the
two petals take the two posts' colours in reverse order.
-/
section

variable {a x l m : Ink} {us : List Pair}

theorem after_pivot (lx : l ≠ x) (la : l ≠ a) (lm : l ≠ m)
    (all : ∀ g ∈ us, g.1 = x ∧ l ≠ g.2) : ∃ v, Fit x m a us l v := by
  induction us generalizing m a with
  | nil => exact ⟨[],.stop lm.symm⟩
  | cons g us ih =>
    obtain ⟨ex,dy⟩ := all g (.head _)
    obtain ⟨i,j,k⟩ := avoids l x g.2
    obtain ⟨v,f⟩ := ih dy i.symm (fun g e => all g (.tail _ e))
    exact ⟨(l, spare l x g.2)::v,
      .next ⟨⟨lm.symm,⟨lx,by rwa [ex]⟩,i.symm,j,by rwa [ex]⟩,la,k⟩ f⟩

theorem pivot (lx : l ≠ x) (la : l ≠ a) (ax : a ≠ x)
    (all : ∀ g ∈ us, g.1 = x ∧ l ≠ g.2 ∧ g.2 ≠ x) (change : ∃ g ∈ us, g.2 ≠ a) :
    ∃ v, Fit x l a us l v := by
  induction us with
  | nil => simp at change
  | cons g us ih =>
    obtain ⟨ex,dy,yx⟩ := all g (.head _)
    by_cases c : g.2 = a
    · obtain ⟨i,j,k⟩ := avoids l x a
      obtain ⟨v,f⟩ := ih (fun g e => all g (.tail _ e)) (by
        obtain ⟨y,e,diff⟩ := change
        exact ⟨y,(List.mem_cons.mp e).resolve_left (by rintro rfl; contradiction),diff⟩)
      exact ⟨(spare l x a, l)::v,
        .next ⟨⟨i.symm,⟨j,by rwa [ex]⟩,i,lx,by rwa [ex]⟩,k,dy⟩ (by rwa [c])⟩
    obtain ⟨v,f⟩ := after_pivot (us := us) lx dy la (fun g e =>
      ⟨(all g (.tail _ e)).1,(all g (.tail _ e)).2.1⟩)
    exact ⟨(g.2, a)::v,
      .next ⟨⟨dy,⟨yx,by rwa [ex]⟩,c,ax,by rwa [ex]⟩,c,Ne.symm c⟩ f⟩

variable {W : Type} {G : SimpleGraph W} {p q : W → Ink}
  {l a r m h : W} {s : List (Tile W)} {t : Tile W} {i : W} {d : Ink}

local notation "I" => (Hole h (t::s))
local notation "J" => (erase G I)

theorem turn_posts (layout : Layout G h l a (t::s) r m)
    (ok : Vertex.Proper J q) (e : q l = q r) (lx : q l ≠ q t.x) (xm : q t.x ≠ q m)
    (la : q l ≠ q a) (ax : q a ≠ q t.x)
    (all : ∀ u ∈ t::s, q u.x = q t.x ∧ q l ≠ q u.h ∧ q u.h ≠ q t.x)
    (diff : ∃ u ∈ t::s, q u.h ≠ q a) :
    ∃ w, Agrees I q w ∧ Vertex.Proper G w ∧ w h = q t.x := by
  have good : ∀ g ∈ (t::s).map (read q), g.1 = q t.x ∧ q l ≠ g.2 ∧ g.2 ≠ q t.x := by
    intro g mg
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp mg
    exact all y my
  obtain ⟨u,mu,neq⟩ := diff
  obtain ⟨v,f⟩ := pivot lx la ax good ⟨_,List.mem_map_of_mem (f := read q) mu,neq⟩
  have endFit : Fit (q t.x) (q l) (q a) ((t::s).map (read q)) (q r) v := by rwa [← e]
  obtain ⟨w,stay,proper,eq,_⟩ := layout.lift ok lx.symm (by rw [← e]; exact lx.symm) xm endFit
  exact ⟨w,stay,proper,eq⟩

end

/-!
## Detecting which part of the fan an exchange splits
-/
section

variable {W : Type} {G : SimpleGraph W} {p : W → Ink}
  {l a r m : W} {s : List (Tile W)} {t : Tile W} {i : W} {d : Ink}

def Side (l r : W) (s : List (Tile W)) (y : W) :=
  y = l ∨ y = r ∨ ∃ u ∈ s, y = u.x

def Post (a : W) (s : List (Tile W)) (y : W) :=
  y = a ∨ ∃ u ∈ s, y = u.h

def Varies (f : W → Prop) (x : W) (B : W → Prop) :=
  ∃ y, B y ∧ ¬(f x ↔ f y)

local notation "C" => (Contact l a (t::s) r)
local notation "D" => (p l + p t.x)
local notation "K" => (Vertex.chains G p D)

theorem Stripe.side (b : Stripe p l a t s r m) (u) (mu : u ∈ t::s) : p u.x = p t.x := by
  rcases List.mem_cons.mp mu with rfl|e
  · rfl
  exact b.sides _ e

theorem Stripe.bits (b : Stripe p l a t s r m) :
    bit D (p l) = bit D (p t.x) ∧ bit D (p l) ≠ bit D (p a) ∧
    bit D (p a) = bit D (p m) ∧ D = p a + p m :=
  (show ∀ l a x m : Ink, l ≠ a → l ≠ x → l ≠ m → a ≠ x → a ≠ m → m ≠ x →
    bit (l+x) l = bit (l+x) x ∧ bit (l+x) l ≠ bit (l+x) a ∧
    bit (l+x) a = bit (l+x) m ∧ l+x = a+m by decide +kernel)
    _ _ _ _ b.la b.lx b.lm b.ax b.am b.mx

theorem Stripe.describe (b : Stripe p l a t s r m) (y) (u : C y) :
    (Side l r (t::s) y ∧ bit D (p l) = bit D (p y)) ∨
    (Post a (t::s) y ∧ bit D (p a) = bit D (p y)) := by
  rcases u with rfl|rfl|rfl|⟨j,e,rfl|rfl⟩
  · exact .inl ⟨.inl rfl,rfl⟩
  · exact .inl ⟨.inr (.inl rfl),by rw [b.lr]⟩
  · exact .inr ⟨.inl rfl,rfl⟩
  · exact .inr ⟨.inr ⟨j,e,rfl⟩,by rw [b.posts _ e]⟩
  exact .inl ⟨.inr (.inr ⟨j,e,rfl⟩),by rw [b.side _ e]; exact b.bits.1⟩

private theorem differ {x y u : W} {f B : W → Prop} (one : f x) (two : ¬f y)
    (a : B x) (b : B y) : Varies f u B := by
  by_cases k : f u
  · exact ⟨y,b,fun e => two (e.mp k)⟩
  exact ⟨x,a,fun e => k (e.mpr one)⟩

theorem marks (b : Stripe p l a t s r m) (sp : Split G p C i D) :
    (bit D (p i) = bit D (p l) ∧ Varies ((K).Reachable i) l (Side l r (t::s))) ∨
    (bit D (p i) = bit D (p a) ∧ Varies ((K).Reachable i) a (Post a (t::s))) := by
  obtain ⟨x,y,cx,cy,by',hx,hy⟩ := sp
  have bx := reach_bit hx
  have eq := bx.symm.trans by'
  rcases b.describe _ cx with ⟨e,u⟩|⟨e,u⟩ <;> rcases b.describe _ cy with ⟨f,v⟩|⟨f,v⟩
  · exact .inl ⟨bx.trans u.symm,differ hx hy e f⟩
  · exact False.elim (b.bits.2.1 (u.trans (eq.trans v.symm)))
  · exact False.elim (b.bits.2.1 (v.trans (eq.symm.trans u.symm)))
  exact .inr ⟨bx.trans u.symm,differ hx hy e f⟩

theorem separate (no : ¬ (bit d (p i) = bit d (p a))) :
    Vertex.flip G p d i a = p a := ite_eq_right (fun k => no (reach_bit k))

theorem flips_same {x y} (eq : p x = p y) (nz : d ≠ 0)
    (no : ¬ ((Vertex.chains G p d).Reachable i x ↔ (Vertex.chains G p d).Reachable i y)) :
    Vertex.flip G p d i x ≠ Vertex.flip G p d i y := by
  unfold Vertex.flip
  split_ifs with a b b
  · exact False.elim (no ⟨fun _ => b,fun _ => a⟩)
  · rw [eq]
    exact (show ∀ x d : Ink, d ≠ 0 → x + d ≠ x by decide +kernel) _ _ nz
  · rw [eq]
    exact (show ∀ x d : Ink, d ≠ 0 → x ≠ x + d by decide +kernel) _ _ nz
  exact False.elim (no ⟨fun e => False.elim (a e),fun e => False.elim (b e)⟩)

theorem flips_other {x y} (eq : p x + p y = d)
    (no : ¬ ((Vertex.chains G p d).Reachable i x ↔ (Vertex.chains G p d).Reachable i y)) :
    Vertex.flip G p d i x = Vertex.flip G p d i y := by
  unfold Vertex.flip
  split_ifs with a b b
  · exact False.elim (no ⟨fun _ => b,fun _ => a⟩)
  · rw [← eq]
    exact (show ∀ x y : Ink, x + (x+y) = y by decide +kernel) _ _
  · rw [← eq]
    exact (show ∀ x y : Ink, x = y + (x+y) by decide +kernel) _ _
  exact False.elim (no ⟨fun e => False.elim (a e),fun e => False.elim (b e)⟩)

end

/-!
## Exact test for exchanges on the useful axis

A component meeting a proper nonempty subset of its boundary class
always suffices. The two classes use different reconstruction rules.
-/
section

variable {W : Type} {G : SimpleGraph W} {p q : W → Ink}
  {l a r m h : W} {s : List (Tile W)} {t : Tile W} {i : W} {d : Ink}

theorem bit_keep (G : SimpleGraph W) (p : W → Ink) (d : Ink) (i y : W) :
    bit d (Vertex.flip G p d i y) = bit d (p y) := by
  unfold Vertex.flip
  split
  · exact same_bit _ _
  rfl

theorem bit_apart {u v : W} (ne : bit d (p u) ≠ bit d (p v)) :
    Vertex.flip G p d i u ≠ Vertex.flip G p d i v := by
  intro e
  apply ne
  exact (bit_keep G p d i u).symm.trans ((congrArg (bit d) e).trans (bit_keep G p d i v))

local notation "I" => (Hole h (t::s))
local notation "J" => (erase G I)
local notation "C" => (Contact l a (t::s) r)
local notation "D" => (p l + p t.x)
local notation "K" => (Vertex.chains J p D)
local notation "v" => (Vertex.flip J p D i)

theorem side_exchange (layout : Layout G h l a (t::s) r m)
    (b : Stripe p l a t s r m) (ok : Vertex.Proper J p)
    (side : bit D (p i) = bit D (p l))
    (diff : Varies ((K).Reachable i) l (Side l r (t::s))) :
    Escapes G h (t::s) p D i := by
  obtain ⟨_,bad,eq,_⟩ := b.bits
  have stay (y) (same : bit D (p y) = bit D (p a)) : v y = p y :=
    separate (fun e => bad (side.symm.trans (e.trans same)))
  have all : ∀ g ∈ (t::s).map (read v), g.2 = v a := by
    intro g mg
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mg
    exact (stay u.h (by rw [b.posts _ mu])).trans ((b.posts _ mu).trans (stay a rfl).symm)
  have pass : Pass (v l) (((t::s).map (read v)).map (bar (v a))) (v r) := by
    obtain ⟨y,pos,diff⟩ := diff
    rcases pos with rfl|rfl|⟨u,mu,rfl⟩
    · exact False.elim (diff Iff.rfl)
    · exact .inl (flips_same b.lr
        ((show ∀ x y : Ink, x ≠ y → x+y ≠ 0 by decide +kernel) _ _ b.lx) diff)
    have mv : read v u ∈ (t::s).map (read v) := List.mem_map_of_mem mu
    exact .inr ⟨_,List.mem_map_of_mem (f := bar (v a)) mv,
      .inr (flips_other (by rw [b.side _ mu]) diff)⟩
  have fit := at_posts all (construct pass)
  have endok : v a ≠ v m := by rw [stay a rfl,stay m eq.symm]; exact b.am
  have right : bit D (p r) ≠ bit D (p a) := by rwa [← b.lr]
  obtain ⟨w,hold,proper,_⟩ := layout.lift (p := v) (Vertex.flip_proper ok)
    (bit_apart bad.symm) (bit_apart right.symm) endok fit
  exact ⟨w,hold,proper⟩

theorem post_exchange (layout : Layout G h l a (t::s) r m)
    (b : Stripe p l a t s r m) (ok : Vertex.Proper J p)
    (post : bit D (p i) = bit D (p a))
    (diff : Varies ((K).Reachable i) a (Post a (t::s))) :
    Escapes G h (t::s) p D i := by
  obtain ⟨same,bad,eq,_⟩ := b.bits
  have stay (y) (e : bit D (p y) = bit D (p l)) : v y = p y :=
    separate (fun c => bad (e.symm.trans (c.symm.trans post)))
  have lr : v l = v r := by rw [stay l rfl,stay r (by rw [← b.lr]),b.lr]
  have lx : v l ≠ v t.x := by rw [stay l rfl,stay _ same.symm]; exact b.lx
  have ax : bit D (p a) ≠ bit D (p t.x) := by rwa [← same,ne_eq,eq_comm]
  have xm : bit D (p t.x) ≠ bit D (p m) := by rwa [← same,← eq]
  have all : ∀ u ∈ t::s, v u.x = v t.x ∧ v l ≠ v u.h ∧ v u.h ≠ v t.x := by
    intro u mu
    refine ⟨?_,bit_apart (by rwa [b.posts _ mu]),bit_apart (by rwa [b.posts _ mu])⟩
    rw [stay _ (by rw [b.side _ mu,← same]),stay _ same.symm,b.side _ mu]
  obtain ⟨y,pos,change⟩ := diff
  rcases pos with rfl|⟨u,mu,rfl⟩
  · exact False.elim (change Iff.rfl)
  have nz := (show ∀ x y : Ink, x ≠ y → x+y ≠ 0 by decide +kernel) _ _ b.lx
  have neq : v u.h ≠ v a := (flips_same (b.posts _ mu).symm nz change).symm
  obtain ⟨w,hold,proper,_⟩ := turn_posts layout (Vertex.flip_proper ok) lr lx (bit_apart xm)
    (bit_apart bad) (bit_apart ax) all ⟨u,mu,neq⟩
  exact ⟨w,hold,proper⟩

theorem exact_split (layout : Layout G h l a (t::s) r m) (b : Stripe p l a t s r m)
    (edges : Edges G l a (t::s) r) (start : G.Adj l a) (ok : Vertex.Proper J p) :
    Escapes G h (t::s) p D i ↔ Split J p C i D := by
  refine ⟨splits layout b edges start,fun u => ?_⟩
  rcases marks b u with ⟨e,f⟩|⟨e,f⟩
  · exact side_exchange layout b ok e f
  exact post_exchange layout b ok e f
end

end
end FourColor.Augment.Local.Port.Dual.Moment.Paired.Stride
