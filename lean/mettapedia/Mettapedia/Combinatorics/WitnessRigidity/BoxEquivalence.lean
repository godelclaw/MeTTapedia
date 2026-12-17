import Mettapedia.Combinatorics.WitnessRigidity.TribesRank

/-!
# Changing the order and bracketing of independent groups

A bijection preserving the median transports subcubes both ways.
It therefore preserves optimum costs for a partition and for a
nonnegative expansion. No coordinate ordering is privileged.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {D E W T : Diagram} {P Q : D.Out → Prop} {R : E.Out → Prop}
  {S : W.Out → Prop} {A : T.Out → Prop} {a b : Bool} {m n s : ℕ}

structure Recode (D : Diagram) (P : D.Out → Prop) (E : Diagram) (R : E.Out → Prop) : Prop where
  left : Formula D
  right : Formula E
  transport : ∃ f : D.Out ≃ E.Out, (∀ x, P x ↔ R (f x)) ∧
    ∀ x y z, f (D.median x y z) = E.median (f x) (f y) (f z)

theorem Recode.refl (t : Formula D) (P : D.Out → Prop) : D.Recode P D P :=
  ⟨t,t,Equiv.refl _,fun _ => Iff.rfl,fun _ _ _ => rfl⟩

theorem Recode.symm (h : D.Recode P E R) : E.Recode R D P := by
  obtain ⟨f,k,e⟩ := h.transport
  refine ⟨h.right,h.left,f.symm,fun x => ?_,fun x y z => ?_⟩
  · simpa using (k (f.symm x)).symm
  apply f.injective
  simp [e]

theorem Recode.trans (h : D.Recode P E R) (g : E.Recode R W S) : D.Recode P W S := by
  obtain ⟨f,k,e⟩ := h.transport
  obtain ⟨r,l,v⟩ := g.transport
  exact ⟨h.left,g.right,f.trans r,fun x => (k x).trans (l _),fun x y z =>
    (congrArg r (e x y z)).trans (v _ _ _)⟩

theorem Recode.prod (h : D.Recode P E R) (g : W.Recode S T A)
    (a b : Bool) (op : Prop → Prop → Prop) :
    (node a D W).Recode (fun x => op (P x.1) (S x.2))
      (node b E T) (fun y => op (R y.1) (A y.2)) := by
  obtain ⟨f,k,e⟩ := h.transport
  obtain ⟨r,l,v⟩ := g.transport
  refine ⟨.node _ h.left g.left,.node _ h.right g.right,Equiv.prodCongr f r,?_,?_⟩
  · intro x
    rw [k,l]
    rfl
  exact fun _ _ _ => Prod.ext (e _ _ _) (v _ _ _)

theorem Recode.assoc (t : Formula D) (u : Formula E) (v : Formula W)
    (P : D.Out → Prop) (R : E.Out → Prop) (S : W.Out → Prop) (a b : Bool) :
    (node a D (node b E W)).Recode (fun x => P x.1 ∨ (R x.2.1 ∨ S x.2.2))
      (node b (node a D E) W) (fun y => (P y.1.1 ∨ R y.1.2) ∨ S y.2) :=
  ⟨.node a t (.node b u v),.node b (.node a t u) v,(Equiv.prodAssoc _ _ _).symm,
    fun _ => or_assoc.symm,fun _ _ _ => rfl⟩

theorem Basic.pull (h : E.Basic R) (t : Formula D)
    {f : D.Out ≃ E.Out} (k : ∀ x y z, f (D.median x y z) = E.median (f x) (f y) (f z)) :
    D.Basic (fun w => R (f w)) := by
  obtain ⟨y,e⟩ := h.inhabited
  obtain ⟨i,p⟩ := h
  apply (convex_iff t ⟨f.symm y,by simpa⟩).mp
  intro x y g v z
  rw [k]
  exact p.convex _ _ g v _

theorem Recode.tiles (h : D.Recode P E R) (v : E.Tiles R n) : D.Tiles P n := by
  obtain ⟨f,k,e⟩ := h.transport
  obtain ⟨I,w,S,a,b,c⟩ := v
  refine ⟨I,w,fun i x => S i (f x),a,fun i => (b i).pull h.left e,fun x => ?_⟩
  rw [k,c]

variable {K : Type*} [Field K] [LinearOrder K]

theorem Recode.positive (h : D.Recode P E R) (v : E.PositiveSum K R n) :
    D.PositiveSum K P n := by
  obtain ⟨f,k,e⟩ := h.transport
  obtain ⟨I,w,S,c,a,b,d,r⟩ := v
  refine ⟨I,w,fun i x => S i (f x),c,a,fun i => (b i).pull h.left e,d,fun x => ?_⟩
  rw [k,r]

theorem Recode.optimum (h : D.Recode P E R) (v : E.Optimum K R n) :
    D.Optimum K P n :=
  ⟨h.tiles v.tiles,fun _ g => v.lower _ (h.symm.positive g)⟩

theorem Tribes.tree (h : D.Tribes m P s) : Formula D := by
  obtain ⟨_,b,_⟩ := h.probe ℚ
  exact b.tree

theorem Tribes.unit (h : D.Tribes m P s) (e : s = 1)
    (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ∃ p : Probe D, p.Group K m P := by
  cases h with
  | one t r x => rw [← r]; exact point_group K t x
  | union a l r =>
    have := l.width.2
    have := r.width.2
    omega

/-- Isolate the last group without assuming any particular shape
of the binary tree used to represent the union. -/
theorem Tribes.split (h : D.Tribes m P s) (e : 2 ≤ s) :
    ∃ (E W : Diagram) (R : E.Out → Prop) (S : W.Out → Prop) (a : Bool),
      E.Tribes m R (s-1) ∧ W.Tribes m S 1 ∧
        D.Recode P (node a E W) (fun x => R x.1 ∨ S x.2) := by
  induction h with
  | one => omega
  | @union D E P R i j a l r _ ih =>
    have := r.width.2
    by_cases v : j = 1
    · subst j
      exact ⟨D,E,P,R,a,l,r,.refl (.node a l.tree r.tree) _⟩
    obtain ⟨W,T,S,A,b,g,f,h⟩ := ih (by omega)
    refine ⟨node a D W,T,(fun x => P x.1 ∨ S x.2),A,b,?_,f,?_⟩
    · rw [show i+j-1 = i+(j-1) by omega]
      exact l.union a g
    have z := (Recode.refl l.tree P).prod h a a Or
    exact z.trans (Recode.assoc l.tree g.tree f.tree P S A a b)

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
