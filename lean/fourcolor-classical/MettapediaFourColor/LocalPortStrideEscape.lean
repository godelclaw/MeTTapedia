import MettapediaFourColor.LocalPortStride
import MettapediaFourColor.LocalPortJoint
import MettapediaFourColor.LocalPortMoment

/-!
# An exchange at the first corner

A path from the terminal to the first side separates the post between
them from every other position of the boundary. If this path is absent,
switching at the terminal makes its colour available as a guard in
the first column. Both alternatives retain actual exterior witnesses.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Paired.Stride
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

section

variable {W : Type} {G : SimpleGraph W} {p : W → Ink}
  {l a x m : W} {n : ℕ} {z : Fin (n + 3) → W}

theorem corner (disk : Divides G z) (left : z 0 = l) (post : z 1 = a)
    (side : z 2 = x) (la : p l ≠ p a) (lx : p l ≠ p x) (lm : p l ≠ p m)
    (ax : p a ≠ p x) (am : p a ≠ p m) (mx : p m ≠ p x)
    (join : (Vertex.chains G p (p l + p x)).Reachable l x) :
    ∀ i, i ≠ 1 → Vertex.flip G p (p a + p m) a (z i) = p (z i) := by
  have axis : p l + p x = p a + p m := (show ∀ l x a m : Ink,
    l ≠ a → l ≠ x → l ≠ m → a ≠ x → a ≠ m → m ≠ x → l+x = a+m by
    decide +kernel) _ _ _ _ la lx lm ax am mx
  have turn : Turn (p ∘ z) (p l + p x) 0 := by
    simp only [Turn, Function.comp_apply, left, zero_add, post]
    exact (show ∀ l a x : Ink, l ≠ a → l ≠ x → a ≠ x →
      bit (l+x) l ≠ bit (l+x) a by decide +kernel) _ _ _ la lx ax
  obtain ⟨j,ne,_,sep⟩ := disk p _ 0 turn
  have linked : (Vertex.chains G p (p l + p x)).Reachable (z 0) (z 2) := by
    rwa [left,side]
  have sides := sep.fixed linked
  have z0 : (0 : Fin (n + 3)).val = 0 := rfl
  have z1 : (1 : Fin (n + 3)).val = 1 := by
    change 1 % (n + 3) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have z2 : (2 : Fin (n + 3)).val = 2 := by
    change 2 % (n + 3) = 2
    exact Nat.mod_eq_of_lt (by omega)
  have alone (i : Fin (n + 3)) : between 0 j i ↔ i = 1 := by
    simp only [between,Fin.lt_def,Fin.le_def,Fin.ext_iff] at sides ne ⊢
    omega
  intro i hi
  refine ite_eq_right ?_
  intro hit
  rw [← axis] at hit
  have reach : (Vertex.chains G p (p l + p x)).Reachable (z 1) (z i) := by rwa [post]
  exact hi ((alone i).mp ((sep.fixed reach).mp ((alone 1).mpr rfl)))

theorem unlinked {h r : W} {s : List (Tile W)} {t : Tile W}
    (layout : Layout G h l a (t::s) r m)
    (ok : Vertex.Proper (erase G (Hole h (t::s))) p)
    (la : p l ≠ p a) (ax : p a ≠ p t.x)
    (ar : p a ≠ p r) (am : p a ≠ p m)
    (posts : ∀ i ∈ t::s, p i.h = p a)
    (miss : ¬ (Vertex.chains (erase G (Hole h (t::s))) p (p l + p t.x)).Reachable l t.x) :
    ∃ q, Agrees (Hole h (t::s)) (Vertex.flip (erase G (Hole h (t::s))) p
      (p l + p t.x) l) q ∧ Vertex.Proper G q ∧ q h = p a := by
  let J := erase G (Hole h (t::s))
  let v := Vertex.flip J p (p l + p t.x) l
  have first : v l = p t.x := flip_root J p l _
  have side : v t.x = p t.x := ite_eq_right miss
  have same {y} (e : p y = p a) : v y = p a := by
    exact (flip_off (G := J) (a := l) (b := y) (c := p t.x)
      (by rwa [e]) (by rw [e]; exact ax.symm)).trans e
  have away {y} (e : p a ≠ p y) : p a ≠ v y := by
    unfold v Vertex.flip
    split
    · next hit =>
        rcases Vertex.two_colours hit with k|k <;> rw [k]
        · rw [show p l + (p l + p t.x) = p t.x from
            (show ∀ u v : Ink, u + (u+v) = v by decide +kernel) _ _]
          exact ax
        rw [show p l + (p l + p t.x) + (p l + p t.x) = p l from
          (show ∀ u v : Ink, u + v + v = u by decide +kernel) _ _]
        exact la.symm
    exact e
  let d := (t::s).map (read v)
  have all : ∀ g ∈ d, g.2 = p a := by
    intro g mg
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp mg
    exact same (posts _ mi)
  have pass : Pass (v l) (d.map (bar (p a))) (v r) :=
    .inr ⟨_,List.mem_map_of_mem (f := bar (p a)) (List.mem_map_of_mem
      (f := read v) (List.mem_cons_self (a := t) (l := s))),.inr (first.trans side.symm)⟩
  have fill := at_posts all (construct pass)
  rw [← same (y := a) rfl] at fill
  obtain ⟨q,f,g,b,_⟩ := layout.lift (p := v) (b := v a) (Vertex.flip_proper ok)
    (by rw [same rfl]; exact away la.symm) (by rw [same rfl]; exact away ar)
    (by rw [same rfl]; exact away am) fill
  exact ⟨q,f,g,b.trans (same rfl)⟩

end

/-!
## An unbounded fan repaired by one actual component exchange

The alternating outside word can be arbitrarily long. Its first post
governs the choice of exchange. No assumption on a successful component
or on the length of an exterior path occurs in the hypotheses.
-/
section

variable {W : Type} {G : SimpleGraph W} {p : W → Ink}
  {l a r m h : W} {n : ℕ} {z : Fin (n + 3) → W} {s : List (Tile W)} {t : Tile W}

local notation "I" => (Hole h (t::s))
local notation "J" => (erase G I)

/-- Only the first three positions and membership of the other
vertices on the remaining arc are needed. -/
structure Corner (E : SimpleGraph W) (z : Fin (n + 3) → W)
    (l a : W) (t : Tile W) (s : List (Tile W)) (r m : W) : Prop where
  disk : Divides E z
  left : z 0 = l
  post : z 1 = a
  side : z 2 = t.x
  rest : ∀ y, y = m ∨ y = r ∨ (∃ i ∈ t::s, y = i.h ∨ y = i.x) →
    ∃ j, j ≠ 1 ∧ z j = y

/-- Two possible choices suffice, made on the *same* initial exterior.
The restored hub uses the old first post or the first side colour. -/
theorem choose_turn (layout : Layout G h l a (t::s) r m)
    (ok : Vertex.Proper J p)
    (protect : (Vertex.chains J p (p l + p t.x)).Reachable l t.x →
       ∀ y, y = m ∨ (∃ i ∈ t::s, y = i.h) →
         Vertex.flip J p (p a + p m) a y = p y)
    (lr : p l = p r) (la : p l ≠ p a) (lx : p l ≠ p t.x) (lm : p l ≠ p m)
    (ax : p a ≠ p t.x) (am : p a ≠ p m) (mx : p m ≠ p t.x)
    (posts : ∀ y ∈ t::s, p y.h = p a) (sides : ∀ y ∈ s, p y.x = p t.x) :
    ∃ v q, Vertex.Step J p v ∧ Vertex.Proper J v ∧ Agrees I v q ∧ Vertex.Proper G q ∧
        ((¬ (Vertex.chains J p (p l + p t.x)).Reachable l t.x ∧
          v = Vertex.flip J p (p l + p t.x) l ∧ q h = p a) ∨
         ((Vertex.chains J p (p l + p t.x)).Reachable l t.x ∧
          v = Vertex.flip J p (p a + p m) a ∧ q h = p t.x)) := by
  have nz : ∀ u v : Ink, u ≠ v → u + v ≠ 0 := by decide +kernel
  by_cases hit : (Vertex.chains J p (p l + p t.x)).Reachable l t.x
  · let v := Vertex.flip J p (p a + p m) a
    have stay := protect hit
    have vl : v l = p l := flip_off la.symm lm.symm
    have vr : v r = p l := (flip_off (G := J) (a := a) (b := r) (c := p m)
      (by rw [← lr]; exact la.symm) (by rw [← lr]; exact lm.symm)).trans lr.symm
    have vm : v m = p m := stay _ (.inl rfl)
    have va : v a = p m := flip_root J p a _
    have reading (y) (u : y ∈ t::s) : read v y = (p t.x, p a) := by
      have ex : p y.x = p t.x := by
        rcases List.mem_cons.mp u with rfl|e
        · rfl
        exact sides _ e
      exact Prod.ext ((flip_off (G := J) (a := a) (b := y.x) (c := p m)
        (by rwa [ex]) (by rwa [ex])).trans ex)
        ((stay _ (.inr ⟨y,u,rfl⟩)).trans (posts y u))
    have same : ∀ g ∈ s.map (read v), g = (p t.x, p a) := by
      intro g mg
      obtain ⟨i,mi,rfl⟩ := List.mem_map.mp mg
      exact reading _ (.tail _ mi)
    have fit : Fit (p t.x) (v l) (v a) ((t::s).map (read v)) (v r)
        ((p a, p m)::(s.map (read v)).map fun _ => (p l, p m)) := by
      rw [vl,va,vr,List.map_cons,reading _ (.head _)]
      exact shift la lx lm ax mx am.symm same
    have proper : Vertex.Proper J v := Vertex.flip_proper ok
    obtain ⟨q,agree,e,hub,_⟩ := layout.lift proper (by rw [vl]; exact lx.symm)
      (by rw [vr]; exact lx.symm) (by rw [vm]; exact mx.symm) fit
    exact ⟨v,q,⟨_,nz _ _ am,a,rfl⟩,proper,agree,e,.inr ⟨hit,rfl,hub⟩⟩
  obtain ⟨q,agree,e,hub⟩ := unlinked layout ok la ax (by rw [← lr]; exact la.symm) am posts hit
  exact ⟨_,q,⟨_,nz _ _ lx,l,rfl⟩,Vertex.flip_proper ok,agree,e,.inl ⟨hit,rfl,hub⟩⟩

theorem escape (layout : Layout G h l a (t::s) r m)
    (bd : Corner J z l a t s r m) (ok : Vertex.Proper J p)
    (lr : p l = p r) (la : p l ≠ p a) (lx : p l ≠ p t.x) (lm : p l ≠ p m)
    (ax : p a ≠ p t.x) (am : p a ≠ p m) (mx : p m ≠ p t.x)
    (posts : ∀ y ∈ t::s, p y.h = p a) (sides : ∀ y ∈ s, p y.x = p t.x) :
    ∃ v q, Vertex.Step J p v ∧ Vertex.Proper J v ∧ Agrees I v q ∧ Vertex.Proper G q ∧
        ((¬ (Vertex.chains J p (p l + p t.x)).Reachable l t.x ∧
          v = Vertex.flip J p (p l + p t.x) l ∧ q h = p a) ∨
         ((Vertex.chains J p (p l + p t.x)).Reachable l t.x ∧
          v = Vertex.flip J p (p a + p m) a ∧ q h = p t.x)) := by
  refine choose_turn layout ok ?_ lr la lx lm ax am mx posts sides
  intro hit y u
  obtain ⟨j,d,rfl⟩ := bd.rest y (u.imp_right fun ⟨i,mi,e⟩ => .inr ⟨i,mi,.inl e⟩)
  exact corner bd.disk bd.left bd.post bd.side la lx lm ax am mx hit j d

end

/-!
## Why one fixed partition of the palette fails

Write “low” for membership in one of two pairs of colours and “high”
for membership in the other. If both terminals and every post are low
and each side is high, no choice of the colours within the pairs can
work. The proof does not even need the hub.
-/
section

variable {W : Type} {G : SimpleGraph W} {p q : W → Ink}
  {l a r : W} {s : List (Tile W)} {d : Ink} {b : F2}

/-- Required edges. Extra edges do not weaken the obstruction. -/
inductive Edges (G : SimpleGraph W) : W → W → List (Tile W) → W → Prop
  | stop {l a r : W} : G.Adj l r → G.Adj a r → Edges G l a [] r
  | next {l a r : W} {t : Tile W} {s : List (Tile W)} :
      G.Adj l t.u → G.Adj a t.u → G.Adj t.x t.u →
      G.Adj t.u t.v → G.Adj t.x t.v → G.Adj t.h t.v →
      Edges G t.v t.h s r → Edges G l a (t::s) r

theorem third : ∀ d u v x : Ink, d ≠ 0 → bit d u = bit d v →
    u ≠ v → u ≠ x → v ≠ x → bit d x ≠ bit d u := by decide +kernel

/-- At every left end, the previous colour and the post
exhaust the low colours. The first petal is therefore
high and the second low. -/
theorem Edges.impossible (edges : Edges G l a s r)
    (nz : d ≠ 0) (lo : bit d (p l) = b) (anchor : bit d (p a) = b)
    (hi : ∀ i ∈ s, bit d (p i.x) ≠ b ∧ bit d (p i.h) = b)
    (endLow : bit d (p r) = b)
    (da : p l ≠ p a) (ok : Vertex.Proper G p) : False := by
  induction edges with
  | @stop l a r lr ar =>
    exact third d _ _ _ nz (lo.trans anchor.symm) da (ok lr) (ok ar)
      (endLow.trans lo.symm)
  | @next l a r t s lu au xu uv xv bv _ ih =>
    obtain ⟨high,post⟩ := hi t (.head _)
    have first : bit d (p t.u) ≠ b := fun u =>
      third d _ _ _ nz (lo.trans anchor.symm) da (ok lu) (ok au) (u.trans lo.symm)
    have same : bit d (p t.u) = bit d (p t.x) := (show ∀ x y b : F2,
        x ≠ b → y ≠ b → x = y by decide +kernel) _ _ _ first high
    have low : bit d (p t.v) = b := (show ∀ x y b : F2, x ≠ y → y ≠ b → x = b by
        decide +kernel) _ _ _ (third d _ _ _ nz same (ok xu).symm (ok uv) (ok xv)) first
    exact ih low post (fun i mi => hi i (.tail _ mi)) endLow (ok bv).symm

/-- A history of arbitrary length along one fixed partition. -/
def Axis (H : SimpleGraph W) (d : Ink) :=
  Relation.ReflTransGen (fun f g : W → Ink => ∃ y, g = Vertex.flip H f d y)

theorem Axis.keeps {H : SimpleGraph W} (walk : Axis H d p q) (y) :
    bit d (q y) = bit d (p y) := by
  induction walk with
  | refl => rfl
  | @tail f g _ mv ih =>
    obtain ⟨i,rfl⟩ := mv
    rw [← ih]
    unfold Vertex.flip
    split
    · exact same_bit _ _
    rfl

theorem no_fixed_axis {h m : W} {v : W → Ink} (layout : Layout G h l a s r m)
    (edges : Edges G l a s r) (start : G.Adj l a) (nz : d ≠ 0)
    (lo : bit d (p l) = b) (anchor : bit d (p a) = b)
    (hi : ∀ i ∈ s, bit d (p i.x) ≠ b ∧ bit d (p i.h) = b)
    (endLow : bit d (p r) = b)
    (walk : Axis (erase G (Hole h s)) d p v)
    (agree : Agrees (Hole h s) v q) (ok : Vertex.Proper G q) : False := by
  have keep (i) (mi : ¬ Hole h s i) : bit d (q i) = bit d (p i) := by
    rw [agree _ mi,walk.keeps]
  refine edges.impossible nz ((keep l layout.left).trans lo)
    ((keep a layout.post).trans anchor) ?_ ((keep r layout.right).trans endLow) (ok start) ok
  intro i mi
  rw [keep _ (layout.rim i mi).1,keep _ (layout.rim i mi).2]
  exact hi i mi

end

/-!
## A single five-sided disk supplies the separation

In the auxiliary labelling, give the hub the initial post colour and
the vacant petals the middle colour. Every later post connects to the
hub through its even petal. These auxiliary values only detect paths.
All exchanges take place on the graph with the entire fan removed.
-/
section

variable {W : Type} {G : SimpleGraph W} {p q : W → Ink}
  {l a r m h : W} {s : List (Tile W)} {t : Tile W}
  {I : W → Prop} {d : Ink} {i j : W}

theorem extend_path (cover : I i) (agree : Agrees I p q)
    (walk : (Vertex.chains (erase G I) p d).Reachable l j) :
    (Vertex.chains (erase G (· = i)) q d).Reachable l j := by
  rw [reachable_iff_reflTransGen] at walk ⊢
  induction walk with
  | refl => exact .refl
  | tail _ step ih =>
    refine .tail ih ⟨⟨fun e => step.1.1 (e.symm ▸ cover),
      fun e => step.1.2.1 (e.symm ▸ cover),step.1.2.2⟩,?_⟩
    rw [agree _ step.1.1,agree _ step.1.2.1,step.2]

local notation "U" => (Hole h (t::s))
local notation "J" => (erase G U)
local notation "E" => (erase G (· = t.u))

theorem shield (layout : Layout G h l a (t::s) r m)
    (disk : Divides E ![l, a, t.x, t.v, h]) (hm : G.Adj h m)
    (even : ∀ i ∈ t::s, G.Adj h i.v ∧ G.Adj i.v i.h)
    (la : p l ≠ p a) (lx : p l ≠ p t.x) (lm : p l ≠ p m)
    (ax : p a ≠ p t.x) (am : p a ≠ p m) (mx : p m ≠ p t.x)
    (posts : ∀ y ∈ t::s, p y.h = p a)
    (hit : (Vertex.chains J p (p l + p t.x)).Reachable l t.x) :
    ∀ y, y = m ∨ (∃ i ∈ t::s, y = i.h) →
      Vertex.flip J p (p a + p m) a y = p y := by
  let c (y) := if y = h then p a else if y ∈ sites (t::s) then p m else p y
  have stay : Agrees U p c := by
    intro y out
    simp [c,show y ≠ h from fun e => out (.inl e),
      show y ∉ sites (t::s) from fun e => out (.inr e)]
  have uh : U t.u := .inr (.head _)
  have past := extend_path uh stay hit
  have cl := stay l layout.left
  have ca := stay a layout.post
  have cx := stay t.x (layout.rim t (.head _)).1
  have cm := stay m layout.middle
  have ch : c h = p a := by simp [c]
  have change := corner (p := c) (m := m) (n := 2) disk (l := l) (a := a) (x := t.x)
    rfl rfl rfl (by rwa [cl,ca]) (by rwa [cl,cx]) (by rwa [cl,cm])
    (by rwa [ca,cx]) (by rwa [ca,cm]) (by rwa [cm,cx]) (by rwa [cl,cx]) 4 (by decide)
  change Vertex.flip E c (c a + c m) a h = c h at change
  rw [ca,cm] at change
  have miss : ¬ (Vertex.chains E c (p a + p m)).Reachable a h := by
    intro path
    rw [Vertex.flip,ite_eq_left path,ch] at change
    exact am ((show ∀ x y : Ink, x + (x+y) = x → x = y by decide +kernel) _ _ change)
  have hu : h ≠ t.u := fun e => layout.fresh (e.symm ▸ List.Mem.head _)
  intro y pos
  refine ite_eq_right ?_
  intro root
  have start := extend_path uh stay root
  apply miss
  rcases pos with rfl|⟨i,mi,rfl⟩
  · have edge : (Vertex.chains E c (p a + p y)).Adj h y :=
      ⟨⟨hu,fun e => layout.middle (e.symm ▸ uh),hm⟩,by rw [ch,cm]⟩
    exact start.trans edge.symm.reachable
  have em := even i mi
  have v := (member mi).2
  have vh : i.v ≠ h := fun e => layout.fresh (e ▸ v)
  have vu : i.v ≠ t.u := by
    intro eq
    have nd := layout.simple
    simp only [sites,List.nodup_cons,List.mem_cons,not_or] at nd
    rcases List.mem_cons.mp mi with rfl|e
    · exact nd.1.1 eq.symm
    exact nd.1.2 (eq ▸ (member e).2)
  have cv : c i.v = p m := by simp [c,v,vh]
  have edge : (Vertex.chains E c (p a + p m)).Adj h i.v :=
    ⟨⟨hu,vu,em.1⟩,by rw [ch,cv]⟩
  have endEdge : (Vertex.chains E c (p a + p m)).Adj i.v i.h :=
    ⟨⟨vu,fun e => (layout.rim i mi).2 (e.symm ▸ uh),em.2⟩,
      by rw [cv,stay _ (layout.rim i mi).2,posts _ mi,add_comm]⟩
  exact start.trans (edge.reachable.trans endEdge.reachable).symm
end

end
end FourColor.Augment.Local.Port.Dual.Moment.Paired.Stride
