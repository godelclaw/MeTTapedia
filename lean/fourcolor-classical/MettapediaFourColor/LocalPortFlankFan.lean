import MettapediaFourColor.LocalPortBatchSpokes

/-!
# Two fans sharing a central edge
-/
namespace FourColor.Augment.Local.Port.Dual.Flank
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Moment.Chamber.Layer.Batch
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {d : Ink}
  {l r s t u v x y a b c e : W}

/-- The path s,a,b,t lies in the link of u.
The first two vertices see l and the last two see r.
The vertices l,a,b,r also see x. -/
structure Fan (H : SimpleGraph W) (l r s t u x a b : W) : Prop where
  sa : H.Adj s a
  ab : H.Adj a b
  bt : H.Adj b t
  su : H.Adj s u
  au : H.Adj a u
  bu : H.Adj b u
  tu : H.Adj t u
  sl : H.Adj s l
  al : H.Adj a l
  br : H.Adj b r
  tr : H.Adj t r
  lx : H.Adj l x
  ax : H.Adj a x
  bx : H.Adj b x
  rx : H.Adj r x

/-- Two remaining colours once the first two are forbidden. -/
theorem unique {X A B C D : Ink} (xa : X ≠ A)
    (bx : B ≠ X) (ba : B ≠ A) (cx : C ≠ X) (ca : C ≠ A)
    (dx : D ≠ X) (da : D ≠ A) (bc : B ≠ C) (bd : B ≠ D) : C = D :=
  (show ∀ x a b c d : Ink, x ≠ a → b ≠ x → b ≠ a → c ≠ x → c ≠ a →
    d ≠ x → d ≠ a → b ≠ c → b ≠ d → c = d by
      set_option synthInstance.maxSize 4096 in decide +kernel)
    _ _ _ _ _ xa bx ba cx ca dx da bc bd

theorem either {X A B C D : Ink} (xa : X ≠ A)
    (bx : B ≠ X) (ba : B ≠ A) (cx : C ≠ X) (ca : C ≠ A)
    (dx : D ≠ X) (da : D ≠ A) (bc : B ≠ C) : B = D ∨ C = D :=
  or_iff_not_imp_left.mpr (unique xa bx ba cx ca dx da bc)

theorem Fan.alternate (h : Fan H l r s t u x a b) (hp : Vertex.Proper H p)
    (same : p l = p r) (diff : p l ≠ p u) : p s ≠ p t := by
  have off : p b ≠ p l := same.symm ▸ hp h.br
  have link : p s = p b :=
    unique diff (hp h.al) (hp h.au) (hp h.sl) (hp h.su)
      off (hp h.bu) (hp h.sa).symm (hp h.ab)
  exact link.symm ▸ hp h.bt

theorem centre (first : Fan H l r s t u x a b) (second : Fan H l r s t v y c e)
    (uv : H.Adj u v) (hp : Vertex.Proper H p) (same : p l = p r) :
    p l = p u ∨ p l = p v := by
  by_contra! h
  apply first.alternate hp same h.1
  have off : p t ≠ p l := same.symm ▸ hp first.tr
  exact unique h.1 h.2.symm (hp uv).symm (hp first.sl) (hp first.su)
    off (hp first.tu) (hp second.su).symm (hp second.tu).symm

end
end FourColor.Augment.Local.Port.Dual.Flank
