import MettapediaFourColor.HexTurnTerminal

/-!
# Odd circuits reached by forcing triangle bits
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

open Chamber.SideBit.Junction (Balanced Solves Trip solve)

/-- Close a partial assignment by the two-equal-corners rule. -/
inductive Infer (G : SimpleGraph V) (seed : V → F2 → Prop) : V → F2 → Prop
  | start {x : V} {c : F2} : seed x c → Infer G seed x c
  | third {x y z : V} {c d : F2} :
      G.Adj x y → G.Adj y z → G.Adj z x → Infer G seed x c → Infer G seed y c →
      c ≠ d → Infer G seed z d

/-- Only use vertices already forced into the specified palette. -/
def OneStep (G : SimpleGraph V) (s : V → F2 → Prop) (c : F2) (x y : V) (d : F2) :=
  G.Adj x y ∧ s x c ∧ s y c ∧ d = 1

def OddCircuit (G : SimpleGraph V) (s : V → F2 → Prop) (c : F2) :=
  ∃ x, Trip (OneStep G s c) x x 1

variable {a b : V → F2 → Prop}

theorem Infer.sound (w : WeakField G r) (s : ∀ ⦃i d⦄, a i d → r i = d)
    (k : Infer G a x c) : r x = c := by
  induction k with
  | start v => exact s v
  | third xy yz zx _ _ ne i j =>
    exact common_bit (j ▸ w xy yz zx (i.trans j.symm)) ne

theorem OddCircuit.mono (h : OddCircuit G a c) (sub : ∀ ⦃i⦄, a i c → b i c) :
    OddCircuit G b c := by
  obtain ⟨i,u⟩ := h
  have move ⦃x y d⦄ (e : Trip (OneStep G a c) x y d) : Trip (OneStep G b c) x y d := by
    induction e with
    | stay => exact .stay _
    | useEdge e => exact .useEdge ⟨e.1,sub e.2.1,sub e.2.2.1,e.2.2.2⟩
    | reverse _ v => exact v.reverse
    | append _ _ u v => exact u.append v
  exact ⟨i,move u⟩

theorem circuit_iff :
    OddCircuit G a c ↔ ¬ ∃ p : V → F2, ∀ ⦃x y⦄, G.Adj x y → a x c → a y c → p x ≠ p y := by
  have hb : (∃ p : V → F2, ∀ ⦃x y⦄, G.Adj x y → a x c → a y c → p x ≠ p y) ↔
      Balanced (OneStep G a c) := by
    rw [← solve]
    constructor
    · rintro ⟨p,hp⟩
      exact ⟨p,fun _ _ _ e =>
        ((f2_add_eq_one_iff_ne _ _).mpr (hp e.1 e.2.1 e.2.2.1)).trans e.2.2.2.symm⟩
    rintro ⟨p,hp⟩
    exact ⟨p,fun _ _ e u v => (f2_add_eq_one_iff_ne _ _).mp (hp ⟨e,u,v,rfl⟩)⟩
  rw [hb]
  constructor
  · rintro ⟨_,u⟩ s
    exact one_ne_zero (s u)
  intro k
  by_contra no
  apply k
  intro i d t
  exact Classical.byContradiction fun e => no ⟨i,(common_bit (Ne.symm e) zero_ne_one) ▸ t⟩

def Bits (r : V → F2) (i : V) (d : F2) := r i = d

theorem unshaded (t : WeakField G r) : OddCircuit G (Bits r) c ↔ ¬ HalfField G r c := by
  rw [circuit_iff]
  simp only [HalfField,t,true_and,Bits]

def Pin (A : V → Prop) (l : V → F2) (x : V) (b : F2) (i : V) (d : F2) :=
  (¬ A i ∧ l i = d) ∨ (i = x ∧ d = b)

variable {A : V → Prop}

theorem forbids {q' : V → Paint} (w : Proper G q') (s : ∀ ⦃i d⦄, a i d → (q' i).1 = d)
    (h : OddCircuit G (Infer G a) c) : False := by
  have odd : OddCircuit G (Bits (fun i => (q' i).1)) c :=
    h.mono (fun _ f => Infer.sound (r := fun i => (q' i).1) w.weak_field s f)
  exact (unshaded w.weak_field).mp odd (w.half_field c)

/-- A pair of odd circuits can obstruct all repairs retaining the
specified bits even when some free vertices are never assigned. -/
theorem fork_blocks
    (block : ∀ d, ∃ c, OddCircuit G (Infer G (Pin A l x d)) c) :
    ¬ Reserved G A l := by
  rintro ⟨p,a,b⟩
  obtain ⟨c,h⟩ := block (p x).1
  apply forbids a _ h
  rintro i d (⟨k,q⟩|⟨rfl,rfl⟩)
  · exact (b i k).trans q
  rfl

end
end FourColor.HexTurn
