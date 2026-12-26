import MettapediaFourColor.LocalPortBendArms
import MettapediaFourColor.LocalPortChamberPivot

/-!
# An exchange at a heptagon next to a pentagon

The seven neighbours of x are y,k,s,u,m,o,w in cyclic order.
The five neighbours of k are x,y,t,l,s. Only the displayed edges
and two covering conditions are needed. The direction a permits
either of the two faces at xy to serve as k.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}
  {b c : W → F2} {i j : W}

variable {x y k w s t : W} {a : Bool} {d : W → F2} {r : Fin 3 → W}

variable {u m o l : W}

theorem distinct (a : Bool) : code a ≠ code (!a) := by cases a <;> decide

theorem bits (a : Bool) (v : F2) : v = code a ∨ v = code (!a) :=
  (show ∀ a : Bool, ∀ v : F2, v = code a ∨ v = code (!a) by decide) a v

/-- Only x moves from the layer of the first triple to the other layer.
Changes in the reverse direction can be arbitrarily numerous. -/
structure Pivot (H : SimpleGraph W) (z : Fin 6 → W) (a : Bool)
    (b c : W → F2) (x : W) : Prop where
  before : Side H z a b
  after : Side H z (!a) c
  bx : b x = code a
  cx : c x = code (!a)
  stay : ∀ i, i ≠ x → b i = code a → c i = code a

theorem Pivot.rev (h : Pivot H z a b c x) : Pivot H z (!a) c b x := by
  refine ⟨h.after,?_,h.cx,?_,?_⟩
  · rw [Bool.not_not]; exact h.before
  · rw [Bool.not_not]; exact h.bx
  intro i e f
  exact (bits a _).resolve_left (fun k => distinct a ((h.stay i e k).symm.trans f))

/-- Among the neighbours of x only y moves. -/
structure Swap (H : SimpleGraph W) (z : Fin 6 → W) (a : Bool)
    (b c : W → F2) (x y : W) : Prop extends Pivot H z a b c x where
  by' : b y = code (!a)
  cy : c y = code a
  same : ∀ i, H.Adj x i → i ≠ y → b i = c i

theorem Swap.rev (h : Swap H z a b c x y) : Swap H z (!a) c b x y := by
  exact ⟨h.toPivot.rev,by rw [Bool.not_not]; exact h.cy,h.by',fun i e f => (h.same i e f).symm⟩

structure Corner (H : SimpleGraph W) (z : Fin 6 → W)
    (x y k s u m o w t l : W) : Prop where
  off : k ∉ Set.range z
  xy : H.Adj x y
  xk : H.Adj x k
  xs : H.Adj x s
  xu : H.Adj x u
  xm : H.Adj x m
  xo : H.Adj x o
  xw : H.Adj x w
  ky : H.Adj k y
  ks : H.Adj k s
  su : H.Adj s u
  um : H.Adj u m
  mo : H.Adj m o
  ow : H.Adj o w
  wy : H.Adj w y
  kt : H.Adj k t
  yt : H.Adj y t
  sl : H.Adj s l
  lt : H.Adj l t
  sy : s ≠ y
  uy : u ≠ y
  my : m ≠ y
  oy : o ≠ y
  tx : t ≠ x
  atX : ∀ i, H.Adj x i → i = y ∨ i = k ∨ i = s ∨ i = u ∨ i = m ∨ i = o ∨ i = w
  atK : ∀ i, H.Adj k i → i = x ∨ i = y ∨ i = s ∨ i = t ∨ i = l

structure Colours (a : Bool) (b c : W → F2) (k s u m o w t : W) : Prop where
  k1 : b k = code (!a)
  k2 : c k = code (!a)
  s1 : b s = code a
  s2 : c s = code a
  u1 : b u = code (!a)
  u2 : c u = code (!a)
  m1 : b m = code a
  m2 : c m = code a
  o1 : b o = code (!a)
  o2 : c o = code (!a)
  w1 : b w = code a
  w2 : c w = code a
  t1 : b t = code a
  t2 : c t = code a

theorem Swap.neighbours (h : Swap H z a b c x y)
    (xi : H.Adj x i) (xj : H.Adj x j) (ij : H.Adj i j)
    (iy : i ≠ y) (jy : j ≠ y) : b i ≠ b j := by
  intro eq
  rcases bits a (b i) with e | e
  · have f := h.bx.trans e.symm
    exact no_triangle h.before.1 xi xj ij f (f.trans eq)
  have f := h.cx.trans (e.symm.trans (h.same i xi iy))
  have g := h.cx.trans (e.symm.trans (eq.trans (h.same j xj jy)))
  exact no_triangle h.after.1 xi xj ij f g

theorem Corner.colours (g : Corner H z x y k s u m o w t l)
    (h : Swap H z a b c x y) (start : b k = code (!a)) :
    Colours a b c k s u m o w t := by
  have pick {i j} (ij : b i ≠ b j) (tag : b i = code (!a)) : b j = code a :=
    (bits a _).resolve_right (fun e => ij (tag.trans e.symm))
  have next {i j} (ij : b i ≠ b j) (tag : b i = code a) : b j = code (!a) :=
    (bits a _).resolve_left (fun e => ij (tag.trans e.symm))
  have bs := pick (h.neighbours g.xk g.xs g.ks g.ky.ne g.sy) start
  have bu := next (h.neighbours g.xs g.xu g.su g.sy g.uy) bs
  have bm := pick (h.neighbours g.xu g.xm g.um g.uy g.my) bu
  have bo := next (h.neighbours g.xm g.xo g.mo g.my g.oy) bm
  have bw := pick (h.neighbours g.xo g.xw g.ow g.oy g.wy.ne) bo
  have bt := pick (fun e => no_triangle h.before.1 g.ky g.kt g.yt
    (start.trans h.by'.symm) e) start
  exact ⟨start,(h.same k g.xk g.ky.ne).symm.trans start,
    bs,(h.same s g.xs g.sy).symm.trans bs,
    bu,(h.same u g.xu g.uy).symm.trans bu,
    bm,(h.same m g.xm g.my).symm.trans bm,
    bo,(h.same o g.xo g.oy).symm.trans bo,
    bw,(h.same w g.xw g.wy.ne).symm.trans bw,
    bt,h.stay t g.tx bt⟩


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
