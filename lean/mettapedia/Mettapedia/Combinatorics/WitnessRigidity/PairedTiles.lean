import Mettapedia.Combinatorics.WitnessRigidity.TribesRank

/-!
# A balanced partition of two independent factors

An even number of groups gives two disjoint regions of shift
minus one and a center of shift zero. Joining either region to
the center gives shift one. The product of two such factors
admits a partition with shift zero everywhere.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {K : Type*} [Field K]
  {m n s : ℕ} {u : ℤ → K} {i j : ℤ}
variable {D E : Diagram} {P Q : D.Out → Prop} {R : E.Out → Prop} {a : Bool}
variable {p : Probe D} {q : Probe E} {t : Probe D}
variable {A B C : D.Out → Prop} {X Y Z : E.Out → Prop} {W : Diagram} {S : W.Out → Prop}
  {w : Probe W}

structure Probe.Triple (p : Probe D) (K : Type*) [Field K] (m : ℕ)
    (P A B C : D.Out → Prop) : Prop where
  split : ∀ x, P x ↔ A x ∨ B x ∨ C x
  ab : ∀ x, A x → ¬ B x
  ac : ∀ x, A x → ¬ C x
  bc : ∀ x, B x → ¬ C x
  left : p.Single K m A (-1)
  right : p.Single K m B (-1)
  center : p.Single K m C 0
  withLeft : p.Single K m (fun x => A x ∨ C x) 1
  withRight : p.Single K m (fun x => B x ∨ C x) 1

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem Probe.Colors.splitOff (h : p.Colors K m P A B 0 1) (g : q.Group K m R) (a : Bool) :
    ∃ U V W, (p.prod q a).Triple K m (fun z => P z.1 ∨ R z.2) U V W := by
  let L : (node a D E).Out → Prop := fun z => B z.1 ∧ ¬R z.2
  let M : (node a D E).Out → Prop := fun z =>
    (A z.1 ∧ ¬R z.2) ∨ (¬B z.1 ∧ R z.2)
  let N : (node a D E).Out → Prop := fun z => B z.1 ∧ R z.2
  refine ⟨L,M,N,?_,?_,?_,?_,h.blue.prod g.failure a,?_,h.blue.prod g.hit a,?_,?_⟩
  · intro z
    rw [h.split]
    unfold L M N
    tauto
  · intro z
    have := h.apart z.1
    unfold L M
    tauto
  · intro z
    unfold L N
    tauto
  · intro z
    unfold M N
    tauto
  · exact (h.red.prod g.failure a).join (h.notBlue.prod g.hit a) (fun _ x y => x.2 y.2)
  · apply (h.blue.prod g.free a).congr
    intro z
    unfold L N
    tauto
  apply ((h.red.prod g.free a).join (h.notRed.prod g.hit a) (fun _ x y => y.1 x.1)).congr
  intro z
  unfold M N
  tauto

omit [LinearOrder K] [IsStrictOrderedRing K]

theorem Probe.Triple.join (h : p.Triple K m P A B C) :
    p.Tiling K m P (fun z => z = 1 ∨ z = -1) := by
  have l := h.left.mono (g := fun z => z = 1 ∨ z = -1) fun _ x => .inr x
  have r := h.withRight.mono (g := fun z => z = 1 ∨ z = -1) fun _ x => .inl x
  exact (l.join r (fun x e w => w.elim (h.ab x e) (h.ac x e))).congr fun x => (h.split x).symm

theorem Probe.Triple.cross (h : p.Triple K m P A B C) (g : q.Triple K m R X Y Z) (a : Bool) :
    (p.prod q a).Single K m (fun z => P z.1 ∧ R z.2) 0 := by
  have first := (h.left.prod g.withLeft a).join (h.withLeft.prod g.right a) (by
    intro z
    have l := g.ab z.2
    have r := g.bc z.2
    tauto)
  have last := (h.right.prod g.withRight a).join (h.withRight.prod g.left a) (by
    intro z
    have l := g.ab z.2
    have r := g.ac z.2
    tauto)
  have mid := first.join last (by
    intro z
    have l := h.ab z.1
    have v := h.ac z.1
    have b := h.bc z.1
    have r := g.ab z.2
    tauto)
  apply (mid.join (h.center.prod g.center a) (by
    intro z
    have l := h.ac z.1
    have r := h.bc z.1
    have i := g.ac z.2
    have j := g.bc z.2
    tauto)).congr
  intro z
  rw [h.split,g.split]
  tauto

theorem Probe.Triple.prodRight (h : p.Triple K m P A B C) (g : q.Single K m R 0)
    (a : Bool) : ∃ U V W, (p.prod q a).Triple K m (fun z => P z.1 ∧ R z.2) U V W := by
  refine ⟨_,_,_,?_,?_,?_,?_,h.left.prod g a,h.right.prod g a,h.center.prod g a,?_,?_⟩
  · intro z
    rw [h.split]
    tauto
  · exact fun _ l r => h.ab _ l.1 r.1
  · exact fun _ l r => h.ac _ l.1 r.1
  · exact fun _ l r => h.bc _ l.1 r.1
  · exact (h.withLeft.prod g a).congr fun z => by tauto
  exact (h.withRight.prod g a).congr fun z => by tauto

theorem Probe.Triple.prodLeft (h : q.Triple K m R X Y Z) (g : p.Single K m P 0)
    (a : Bool) : ∃ U V W, (p.prod q a).Triple K m (fun z => P z.1 ∧ R z.2) U V W := by
  refine ⟨_,_,_,?_,?_,?_,?_,g.prod h.left a,g.prod h.right a,g.prod h.center a,?_,?_⟩
  · intro z
    rw [h.split]
    tauto
  · exact fun _ l r => h.ab _ l.2 r.2
  · exact fun _ l r => h.ac _ l.2 r.2
  · exact fun _ l r => h.bc _ l.2 r.2
  · exact (g.prod h.withLeft a).congr fun z => by tauto
  exact (g.prod h.withRight a).congr fun z => by tauto

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
