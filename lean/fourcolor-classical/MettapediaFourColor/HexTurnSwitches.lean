import MettapediaFourColor.HexTurnPost

/-!
# Choose the orientation of every marked path from just its two end tests
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open FourColor.Augment.Local.Port.Wheel.Parallel
open FourColor.Augment.Local.Port.Dual.Moment
open FourColor.Augment.Local.Port.Dual
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {l r p q : V → F2} {x y u v : V} {z : Fin 5 → V} {c : F2}

open Relation

/-- All choices of direction, one per connected string of changes. -/
def Along (G : SimpleGraph V) (l r : V → F2) :=
  ReflTransGen fun a b => Mark l r a ∧ Mark l r b ∧ G.Adj a b

def Aligned (G : SimpleGraph V) (l r w : V → F2) :=
  (∀ i, l i = r i → w i = r i) ∧ AlternatingOn G l r w

def Rejects (G : SimpleGraph V) (l r w : V → F2) (c : F2) (p : V → F2) (x : V) :=
  Mark l r x ∧ Tip G l r x ∧ w x = c ∧ ¬ CoverAt G l r c p x

/-- The comparison at one end or the comparison at the other must work.
Different strings can share posts and exterior components. -/
def Choice (G : SimpleGraph V) (l r : V → F2) (c : F2) (p : V → F2) :=
  FrameShade G l r c p ∧ ∀ ⦃x y⦄, Along G l r x y →
    Rejects G l r l c p x → Rejects G l r r c p y → False

def ShiftFor (G : SimpleGraph V) (l r : V → F2) (c : F2) (p : V → F2) (y : V) :=
  ∃ x, Rejects G l r l c p x ∧ Along G l r x y

theorem ShiftFor.forward (a : ShiftFor G l r c p x)
    (dx : Mark l r x) (dy : Mark l r y) (e : G.Adj x y) : ShiftFor G l r c p y := by
  obtain ⟨i,u,v⟩ := a
  exact ⟨i,u,v.tail ⟨dx,dy,e⟩⟩

variable {w : V → F2} [G.LocallyFinite] [Finite V] (geo : WheelGeometricDomain.Data R)
  (h : Wires G l r)
include geo h

theorem Wires.follows (alt : Aligned G l r w) (a : Along G l r x y)
    (first : w x = r x) : w y = r y := by
  induction a with
  | refl => exact first
  | tail _ e ih =>
    obtain ⟨d,f,j⟩ := e
    exact common_bit (alt.2 d f j) (ih.symm ▸ h.stripe geo d f j)

theorem Wires.aligned_shift : Aligned G l r (swapAlong r l (ShiftFor G l r c p)) := by
  constructor
  · intro y a
    simp [swapAlong,a]
  intro i j m n e
  have eq : ShiftFor G l r c p i ↔ ShiftFor G l r c p j :=
    ⟨fun a => a.forward m n e,fun b => b.forward n m e.symm⟩
  simp only [swapAlong,eq]
  split
  · exact h.stripe geo m n e
  exact h.old_stripe geo m n e

theorem Wires.weak_shift (a : Aligned G l r w) : WeakField G w := by
  have one {i j : V} (ij : G.Adj i j) (wi : w i = r i) (di : Mark l r i) :
      w j = r j := by
    by_cases dj : Mark l r j
    · exact h.follows geo a (.single ⟨di,dj,ij⟩) wi
    exact a.1 _ (Classical.byContradiction dj)
  intro i j k ij jk ki
  by_cases di : w i ≠ l i
  · have m : Mark l r i := fun t => di ((a.1 _ t).trans t.symm)
    have f : w i = r i := common_bit di.symm m
    rw [f,one ij f m,one ki.symm f m]
    exact h.t ij jk ki
  by_cases dj : w j ≠ l j
  · have m : Mark l r j := fun t => dj ((a.1 _ t).trans t.symm)
    have f : w j = r j := common_bit dj.symm m
    rw [one ij.symm f m,f,one jk f m]
    exact h.t ij jk ki
  by_cases dk : w k ≠ l k
  · have m : Mark l r k := fun t => dk ((a.1 _ t).trans t.symm)
    have f : w k = r k := common_bit dk.symm m
    rw [one ki f m,one jk.symm f m,f]
    exact h.t ij jk ki
  rw [not_not.mp di,not_not.mp dj,not_not.mp dk]
  exact h.s ij jk ki

theorem Wires.choice_iff :
    Choice G l r c p ↔ ∃ w q, Aligned G l r w ∧ HalfField G w c ∧
        Shading G w c q ∧ ∀ i, l i = r i → q i = p i := by
  constructor
  · rintro ⟨a,no⟩
    let w := swapAlong r l (ShiftFor G l r c p)
    have align : Aligned G l r w := h.aligned_shift geo
    have ends : Mouths G l r w c p := by
      intro i d t e
      by_contra fail
      by_cases sh : ShiftFor G l r c p i
      · have rc : r i = c := by simpa [w,swapAlong,sh] using e
        obtain ⟨j,o,k⟩ := sh
        exact no k o ⟨d,t,rc,fail⟩
      have lc : l i = c := by simpa [w,swapAlong,sh] using e
      exact sh ⟨i,⟨d,t,lc,fail⟩,.refl⟩
    obtain ⟨q,s,unchanged⟩ := (h.ends_iff geo align.1 align.2).mp ⟨a,ends⟩
    exact ⟨w,q,align,⟨h.weak_shift geo align,q,s⟩,s,unchanged⟩
  rintro ⟨w,q,a,_,s,f⟩
  obtain ⟨core,b⟩ := (h.ends_iff geo a.1 a.2).mpr ⟨q,s,f⟩
  refine ⟨core,?_⟩
  rintro i j z ⟨di,t,li,n⟩ ⟨dj,u,rj,m⟩
  have eq : w i = r i :=
    (one_of_two di (w i)).resolve_left fun e => n (b di t (e.trans li))
  exact m (b dj u ((h.follows geo a z eq).trans rj))

end
end FourColor.HexTurn
