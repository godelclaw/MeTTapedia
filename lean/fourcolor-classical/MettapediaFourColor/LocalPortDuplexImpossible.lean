import MettapediaFourColor.LocalPortDuplexRectangle

/-!
# Forcing the forbidden rectangle at an adjacent pair
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Duplex
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore RimWord Port.Dual.Moment
variable {W : Type} {G H : SimpleGraph W} {x y i j : W} {p q r : W → Ink}
  {a b c d e f t : Ink} {z : Fin 6 → W} {S : Finset (W → Ink)}
  {w : Word 6}

theorem grid (small : S.card ≤ 4) (f : Full S a) (g : Full S b)
    (u : a ≠ b) (v : a ≠ c) (w : b ≠ c) (hp : p ∈ S) (hq : q ∈ S)
    (ne : p ≠ q) (k : Line p q c) : ∃ r ∈ S, ∃ s ∈ S, Rectangle p q r s a b c := by
  obtain ⟨r,hr,l,j⟩ := f p hp
  obtain ⟨s,hs,m,h⟩ := g p hp
  have qr : q ≠ r := fun e => ne (k.only (e.symm ▸ j) v.symm)
  have qs : q ≠ s := fun e => ne (k.only (e.symm ▸ h) w.symm)
  have rs : r ≠ s := fun e => l (j.only (e.symm ▸ h) u)
  have ex := @four_cases _ S p q r s
  refine ⟨r,hr,s,hs,u,v,w,k,j,?_,h,?_⟩
  · obtain ⟨o,ho,n,i⟩ := f q hq
    rcases four_cases small hp hq hr hs ne l m qr qs rs ho with rfl|rfl|rfl|rfl
    · exact (ne (i.symm.only k v)).elim
    · exact (n rfl).elim
    · exact (ne ((j.trans i.symm).only k v)).elim
    exact i
  obtain ⟨o,ho,n,i⟩ := g q hq
  rcases four_cases small hp hq hr hs ne l m qr qs rs ho with rfl|rfl|rfl|rfl
  · exact (ne (i.symm.only k w)).elim
  · exact (n rfl).elim
  · exact i
  exact (ne ((h.trans i.symm).only k w)).elim

theorem excluded {s : W → Ink} (v : PairPatch G x y z) (con : G.Connected)
    (cl : Moment.Closed (away2 G x y) S)
    (hp : p ∈ fibre S x y z w t t) (hq : q ∈ fibre S x y z w t t)
    (hr : r ∈ S) (hs : s ∈ S) (h : Rectangle p q r s a b c) : p = q := by
  obtain ⟨j,l,n,k⟩ := at_fibre.mp hp
  obtain ⟨i,l',n',k'⟩ := at_fibre.mp hq
  have f := h.constant (cl.good _ j) (cl.good _ i) (cl.good _ hr) (cl.good _ hs)
  funext u
  by_cases e : u = x
  · rw [e,l,l']
  by_cases a : u = y
  · rw [a,n,n']
  have m : p u + q u = p (z 0) + q (z 0) := single_outside v con f e a
  have b : p (z 0) = q (z 0) := congrFun (k.trans k'.symm) 0
  exact (show ∀ x y v w : Ink, x+y = v+w → v = w → x = y by decide +kernel) _ _ _ _ m b

variable [Fintype W] [G.LocallyFinite] {R : Data G}

theorem impossible (l : Block G R x y z S) : False := by
  let a : Ink := 0
  let b : Ink := (0,1)
  let c : Ink := (1,0)
  let d : Ink := (1,1)
  have m : Names a b c d := by constructor <;> decide +revert
  obtain ⟨_,_,p,hp,q,hq,k,_,g⟩ := cycle_exit l m
  obtain ⟨_,r,_,s,u⟩ := grid (at_most l m d) (full₁ l m d) (full₂ l m d)
    (fun e => m.bc (add_left_cancel e)) (fun e => m.bd (add_left_cancel e))
    (fun e => m.cd (add_left_cancel e)) hp hq k g
  exact k (excluded l.patch l.con l.cl hp hq (at_fibre.mp r).1 (at_fibre.mp s).1 u)

end
end FourColor.Augment.Local.Port.Vertex.Tally.Duplex
