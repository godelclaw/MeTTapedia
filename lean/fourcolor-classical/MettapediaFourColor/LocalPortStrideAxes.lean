import MettapediaFourColor.LocalPortStrideExact

/-!
# All three axes of a striped fan

The partition with L and M together cannot work. The edges of
the rim itself join both terminals through M and all the posts
and sides along their alternating path. The partition with L
and A together is already excluded by the column invariant.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Paired.Stride
open SimpleGraph Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

section

variable {W : Type} {G : SimpleGraph W} {p q : W → Ink}
  {l a r m h : W} {s : List (Tile W)} {t : Tile W} {i : W} {d : Ink}

inductive Lace (G : SimpleGraph W) : W → List (Tile W) → Prop
  | nil {a : W} : Lace G a []
  | cons {a : W} {t : Tile W} {s : List (Tile W)} :
      G.Adj a t.x → G.Adj t.x t.h → Lace G t.h s → Lace G a (t::s)

theorem Lace.chain {x : Ink} (lace : Lace G a s)
    (all : ∀ u ∈ s, p u.h = p a ∧ p u.x = x) :
    ∀ u ∈ s, (Vertex.chains G p (p a + x)).Reachable a u.x ∧
      (Vertex.chains G p (p a + x)).Reachable a u.h := by
  induction lace with
  | nil => simp
  | @cons a v s u e _ ih =>
    obtain ⟨eq,b⟩ := all v (.head _)
    have l : (Vertex.chains G p (p a + x)).Adj a v.x := ⟨u,by rw [b]⟩
    have r : (Vertex.chains G p (p a + x)).Adj v.x v.h := ⟨e,by rw [b,eq,add_comm]⟩
    have next := l.reachable.trans r.reachable
    intro w mw
    rcases List.mem_cons.mp mw with rfl|a
    · exact ⟨l.reachable,next⟩
    have seq := ih (fun j e => by rw [eq]; exact all j (.tail _ e)) w a
    rw [eq] at seq
    exact ⟨next.trans seq.1,next.trans seq.2⟩

local notation "C" => (Contact l a (t::s) r)
local notation "D" => (p l + p t.x)
local notation "B" => (p l + p m)

theorem closed_axis (b : Stripe p l a t s r m) (lace : Lace G a (t::s))
    (lm : G.Adj l m) (rm : G.Adj r m) : ¬ Split G p C i B := by
  have swap : B = p a + p t.x :=
    (show ∀ l a m x : Ink, l ≠ a → l ≠ x → l ≠ m → a ≠ x → a ≠ m → m ≠ x →
      l+m = a+x by decide +kernel) _ _ _ _ b.la b.lx b.lm b.ax b.am b.mx
  have lo : (Vertex.chains G p B).Adj l m := ⟨lm,rfl⟩
  have hi : (Vertex.chains G p B).Adj r m := ⟨rm,by rw [← b.lr]⟩
  have sep : bit B (p l) ≠ bit B (p a) := (show ∀ l m a : Ink, l ≠ m → l ≠ a →
    a ≠ m → bit (l+m) l ≠ bit (l+m) a by decide +kernel) _ _ _ b.lm b.la b.am
  have on (y) (u : C y) : (Vertex.chains G p B).Reachable l y ∨
      (Vertex.chains G p B).Reachable a y := by
    have rest := lace.chain (p := p) (x := p t.x) fun j e => ⟨b.posts _ e,b.side _ e⟩
    rw [← swap] at rest
    rcases u with rfl|rfl|rfl|⟨j,e,rfl|rfl⟩
    exacts [.inl (.refl _),.inl (lo.reachable.trans hi.reachable.symm),.inr (.refl _),
      .inr (rest j e).2,.inr (rest j e).1]
  rintro ⟨x,y,cx,cy,by',hx,hy⟩
  have eq := (reach_bit hx).symm.trans by'
  rcases on _ cx with u|u <;> rcases on _ cy with v|v
  · exact hy (hx.trans (u.symm.trans v))
  · exact sep ((reach_bit u).trans (eq.trans (reach_bit v).symm))
  · exact sep ((reach_bit v).trans (eq.symm.trans (reach_bit u).symm))
  exact hy (hx.trans (u.symm.trans v))

local notation "I" => (Hole h (t::s))
local notation "J" => (erase G I)

structure Frame (G : SimpleGraph W) (h l a : W) (t : Tile W)
    (s : List (Tile W)) (r m : W) : Prop where
  layout : Layout G h l a (t::s) r m
  edges : Edges G l a (t::s) r
  start : G.Adj l a
  lace : Lace (erase G (Hole h (t::s))) a (t::s)
  lm : G.Adj l m
  rm : G.Adj r m

/-- Exact for an arbitrary root anywhere in the exterior and any
nonzero difference. No assumption of a planar embedding is needed. -/
theorem single (frame : Frame G h l a t s r m) (b : Stripe p l a t s r m)
    (ok : Vertex.Proper J p) (nz : d ≠ 0) :
    Escapes G h (t::s) p d i ↔ d = D ∧ Split J p C i d := by
  have k := frame.layout
  constructor
  · intro win
    have sp := splits k b frame.edges frame.start win
    refine ⟨?_,sp⟩
    have axes : d = D ∨ d = p l + p a ∨ d = B :=
      (show ∀ l a x m d : Ink, l ≠ a → l ≠ x → l ≠ m → a ≠ x → a ≠ m → m ≠ x →
        d ≠ 0 → d = l+x ∨ d = l+a ∨ d = l+m by decide +kernel)
        _ _ _ _ _ b.la b.lx b.lm b.ax b.am b.mx nz
    rcases axes with e|rfl|rfl
    · exact e
    · obtain ⟨w,hold,legal⟩ := win
      have low : bit (p l + p a) (p l) = bit (p l + p a) (p a) :=
        (show ∀ x y : Ink, bit (x+y) x = bit (x+y) y by decide +kernel) _ _
      refine (no_fixed_axis k frame.edges frame.start nz rfl low.symm ?_
        (by rw [← b.lr]) (.single ⟨i,rfl⟩) hold legal).elim
      intro u e
      rw [b.posts _ e,b.side _ e]
      exact ⟨third _ _ _ _ nz low b.la b.lx b.ax,low.symm⟩
    exact (closed_axis b frame.lace ⟨k.left,k.middle,frame.lm⟩
      ⟨k.right,k.middle,frame.rm⟩ sp).elim
  rintro ⟨rfl,sp⟩
  exact (exact_split k b frame.edges frame.start ok).mpr sp

end

/-!
## Reading the edges needed for the exact exchange test
-/
section

variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {h : W} {n u : ℕ} {f z : ℕ → W} {t : Tile W} {s : List (Tile W)}

theorem Lace.trim {x : W} {I : W → Prop} (lace : Lace G x s)
    (first : ¬I x) (rest : ∀ i ∈ s, ¬I i.x ∧ ¬I i.h) : Lace (erase G I) x s := by
  induction lace with
  | nil => exact .nil
  | @cons a v s left right tail ih =>
    obtain ⟨side,post⟩ := rest _ (.head _)
    exact .cons ⟨first,side,left⟩ ⟨side,post,right⟩ (ih post fun i mi => rest i (.tail _ mi))

variable [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
include geo

theorem Petals.lace (b : Petals R h f z u n) : Lace G (z u) (columns f z u n) := by
  induction n generalizing u with
  | zero => exact .nil
  | succ n ih =>
    have left := b u le_rfl (by omega)
    have right := b (u+1) (by omega) (by omega)
    exact .cons (left.edge geo.triangular 2) (right.edge geo.triangular 2) (ih b.next)

theorem frame (o : Outline G h f n) (b : Petals R h f z 0 n)
    (shape : columns f z 0 n = t::s)
    (lm : G.Adj (f 0) (f (2 * n + 2))) (rm : G.Adj (f (2 * n + 1)) (f (2 * n + 2))) :
    Frame G h (f 0) (z 0) t s (f (2 * n + 1)) (f (2 * n + 2)) := by
  have pos : 0 < n := by
    cases n
    · simp [columns] at shape
    omega
  have c := b 0 le_rfl (by omega)
  have lay := layout geo o b pos
  have edges := b.edges geo (c.spoke 1).symm (c.spoke 2).symm
  have lace := b.lace geo
  simp only [zero_add,shape] at lay edges lace
  exact ⟨lay,edges,c.edge geo.triangular 1,lace.trim lay.post lay.rim,lm,rm⟩

open Pentads.Curvature.Seam

theorem rim_frame [Finite W] {r Z : Fin (2 * n + 3) → W} (o : RimAt R h r) (op : Opposite R r Z)
    (five : ∀ i, 0 < i → i ≤ 2 * n → G.degree (index r i) = 5)
    (shape : columns (index r) (index Z) 0 n = t::s) :
    Frame G h (index r 0) (index Z 0) t s (index r (2 * n + 1)) (index r (2 * n + 2)) := by
  refine frame geo (outline o) (petals geo o op five) shape ?_ ?_
  · have step := o.edge geo.triangular ((2 * n + 2 : ℕ) : Fin (2 * n + 3))
    rw [← Nat.cast_add_one,show (↑(2 * n + 2+1 : ℕ) : Fin (2 * n + 3)) = 0 by
      apply Fin.ext; rw [Fin.val_natCast,Nat.mod_self]; rfl] at step
    simpa only [index,Nat.cast_zero] using step.symm
  have step := o.edge geo.triangular ((2 * n + 1 : ℕ) : Fin (2 * n + 3))
  rw [← Nat.cast_add_one] at step
  exact step

end

/-!
## Opposite decisions on the same rim

In one exterior all posts belong to a common component. In the
other the sides and both terminals belong to a common component.
Only a change of side at a possible root could make the same
exchange successful on both. It matters in which direction the
colour changes there.
-/
section

variable {W : Type} {G : SimpleGraph W} {p q : W → Ink}
  {l a r m h : W} {s : List (Tile W)} {t : Tile W} {i : W} {d : Ink}

theorem varies_off {H : SimpleGraph W} {B : W → Prop}
    (tie : ∀ y, B y → H.Reachable a y) (chg : Varies (H.Reachable i) a B) : False := by
  obtain ⟨y,e,no⟩ := chg
  exact no ⟨fun f => f.trans (tie y e),fun f => f.trans (tie y e).symm⟩

local notation "I" => (Hole h (t::s))
local notation "J" => (erase G I)
local notation "D" => (p l + p t.x)

/-- This excludes a single common rooted move, even one rooted away
from the boundary. The two exteriors need not agree away from the rim. -/
theorem opposed (frame : Frame G h l a t s r m) (b : Stripe p l a t s r m)
    (b' : Stripe q l a t s r m) (good : Vertex.Proper J p) (good' : Vertex.Proper J q)
    (left : p l = q l) (side : p t.x = q t.x)
    (posts : ∀ y, Post a (t::s) y → (Vertex.chains J p D).Reachable a y)
    (sides : ∀ y, Side l r (t::s) y → (Vertex.chains J q D).Reachable l y)
    (keep : ∀ j, bit D (p j) = bit D (p l) → bit D (q j) = bit D (q l))
    (nz : d ≠ 0) : ¬(Escapes G h (t::s) p d i ∧ Escapes G h (t::s) q d i) := by
  rintro ⟨u,v⟩
  obtain ⟨rfl,s⟩ := (single frame b good nz).mp u
  obtain ⟨e,z⟩ := (single frame b' good' nz).mp v
  obtain ⟨near,_⟩ := (marks b s).resolve_right (fun k => varies_off posts k.2)
  rw [e] at z sides
  obtain ⟨far,_⟩ := (marks b' z).resolve_left (fun k => varies_off sides k.2)
  have both := keep i near
  rw [left,side] at both
  exact b'.bits.2.1 (both.symm.trans far)
end

end
end FourColor.Augment.Local.Port.Dual.Moment.Paired.Stride
