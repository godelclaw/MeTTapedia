import Mettapedia.Combinatorics.WitnessRigidity.Surplus

/-!
# Testing subcube representations on a product of rows and columns

Rows and columns can encode whole groups of leaves. A subcube
restricts to a rectangle when the encoding splits across the two
sides. This supports both fooling-set and linear rank tests.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {D E : Diagram} {P : D.Out → Prop} {a : Bool} {i j k : ℕ}
  {X Y : Type} {f : X → X → D.Out} {g : Y → Y → E.Out}

def Convex (D : Diagram) (P : D.Out → Prop) : Prop :=
  ∀ x y, P x → P y → ∀ z, P (D.median x y z)

theorem Box.convex (h : D.Box P i) : D.Convex P := by
  induction h with
  | point u =>
    rintro x y rfl rfl z
    exact Diagram.median_same _ _ _
  | free => exact fun _ _ _ _ _ => trivial
  | pair _ _ _ ih ik =>
    exact fun _ _ p q z => ⟨ih _ _ p.1 q.1 z.1,ik _ _ p.2 q.2 z.2⟩

def Cross (D : Diagram) (f : X → X → D.Out) : Prop :=
  ∀ x y z w, D.median (f x y) (f z w) (f x w) = f x w

theorem Cross.left (t : Formula D) (u : X → D.Out) : D.Cross (fun x _ => u x) := by
  have e (x y : D.Out) : D.median x y x = x := by
    clear u
    induction t with
    | inner => rfl
    | outer s =>
      change Bool at x y
      cases x <;> cases y <;> rfl
    | node a _ _ ih ik => exact Prod.ext (ih _ _) (ik _ _)
  exact fun _ _ _ _ => e _ _

theorem Cross.right (t : Formula D) (u : X → D.Out) : D.Cross (fun _ y => u y) := by
  have e (x y : D.Out) : D.median x y y = y := by
    clear u
    induction t with
    | inner => rfl
    | outer s =>
      change Bool at x y
      cases x <;> cases y <;> rfl
    | node a _ _ ih ik => exact Prod.ext (ih _ _) (ik _ _)
  exact fun _ _ _ _ => e _ _

theorem Cross.prod (h : D.Cross f) {u : X → X → E.Out} (l : E.Cross u) (a : Bool) :
    (node a D E).Cross (fun x y => (f x y,u x y)) :=
  fun x y z w => Prod.ext (h x y z w) (l x y z w)

theorem Cross.map (h : D.Cross f) (p q : Y → X) :
    D.Cross (fun x y => f (p x) (q y)) :=
  fun x y z w => h (p x) (q y) (p z) (q w)

theorem Cross.rectangle (h : D.Cross f) (p : D.Box P i) (x y z w : X)
    (e : P (f x y)) (r : P (f z w)) : P (f x w) := by
  have := p.convex _ _ e r (f x w)
  rwa [h x y z w] at this

theorem Cross.separate (h : D.Cross f) (q : D.Basic P) :
    ∃ r s : X → Prop, ∀ x y, P (f x y) ↔ r x ∧ s y := by
  obtain ⟨i,p⟩ := q
  exact ⟨fun x => ∃ y, P (f x y),fun y => ∃ x, P (f x y),fun x y =>
    ⟨fun e => ⟨⟨y,e⟩,⟨x,e⟩⟩,fun ⟨⟨u,e⟩,⟨v,r⟩⟩ => h.rectangle p x u v y e r⟩⟩

structure Fooling (D : Diagram) (P : D.Out → Prop) (f : X → X → D.Out) : Prop where
  cross : D.Cross f
  diagonal : ∀ i, P (f i i)
  distinguish : ∀ i j, P (f i j) → P (f j i) → i = j

theorem Fooling.lower [Fintype X] (g : D.Fooling P f) (t : D.Cover P k) :
    Fintype.card X ≤ k := by
  obtain ⟨I,m,S,c,h,e⟩ := t
  choose r hr using fun i => (e _).mp (g.diagonal i)
  apply le_trans (Fintype.card_le_of_injective r _) c
  intro i j eq
  have v := hr j
  rw [← eq] at v
  obtain ⟨d,x⟩ := h (r i)
  exact g.distinguish i j
    ((e _).mpr ⟨_,g.cross.rectangle x _ _ _ _ (hr i) v⟩)
    ((e _).mpr ⟨_,g.cross.rectangle x _ _ _ _ v (hr i)⟩)

theorem Full.join (h : D.Full) (k : E.Side a) : (node a D E).Full := by
  rintro (b|i|j|⟨i,j⟩)
  · obtain ⟨w,e⟩ := h (.inl b)
    obtain ⟨v,s⟩ := k.neutral
    exact ⟨(w,v),by simp [node,e,s,step]⟩
  · obtain ⟨w,e⟩ := h (.inr i)
    obtain ⟨v,s⟩ := k.neutral
    exact ⟨(w,v),(left_iff (x := D.cut w) (y := E.cut v) i).mpr ⟨e,s⟩⟩
  · obtain ⟨w,e⟩ := h (.inl (!a))
    obtain ⟨v,s⟩ := k.active j
    exact ⟨(w,v),(right_iff (x := D.cut w) (y := E.cut v) j).mpr ⟨e,s⟩⟩
  obtain ⟨w,e⟩ := h (.inr i)
  obtain ⟨v,s⟩ := k.active j
  exact ⟨(w,v),(pair_iff (x := D.cut w) (y := E.cut v) i j).mpr ⟨e,s⟩⟩

theorem convex_prod (t : Formula D) (u : Formula E) (P : (node a D E).Out → Prop) (h : (node a D E).Convex P)
    (x : D.Out) (y : E.Out) :
    P (x,y) ↔ (∃ v, P (x,v)) ∧ ∃ u, P (u,y) := by
  refine ⟨fun e => ⟨⟨_,e⟩,⟨_,e⟩⟩,?_⟩
  rintro ⟨⟨v,e⟩,⟨w,i⟩⟩
  have k := h _ _ e i (x,y)
  change P (D.median x w x,E.median v y y) at k
  have l : D.median x w x = x := Cross.left t id x x w w
  have r : E.median v y y = y := Cross.right u id v v y y
  rw [l,r] at k
  exact k

theorem convex_iff (t : Formula D) (e : ∃ w, P w) :
    D.Convex P ↔ D.Basic P := by
  refine ⟨fun h => ?_,fun ⟨_,x⟩ => x.convex⟩
  induction t with
  | inner s =>
    obtain ⟨w,r⟩ := e
    exact ⟨0,(Box.point w).of_iff (fun z => by
      have u : z = w := by change Unit at z w; rfl
      simp [u,r])⟩
  | outer s =>
    obtain ⟨w,r⟩ := e
    change Bool at w
    by_cases v : P (!w)
    · apply Exists.intro _ ((Box.free (.outer s)).of_iff ?_)
      intro z
      rcases bool_split w z with i|i
      · exact iff_of_true trivial (i.symm ▸ r)
      exact iff_of_true trivial (i.symm ▸ v)
    refine ⟨0,(Box.point w).of_iff ?_⟩
    intro z
    rcases bool_split w z with i|i
    · exact iff_of_true i (i.symm ▸ r)
    exact iff_of_false (fun k => (Bool.not_eq_self w).mp (i.symm.trans k)) (fun k => v (i ▸ k))
  | @node a D E t u ih ik =>
    obtain ⟨⟨w,v⟩,r⟩ := e
    let L (x : D.Out) := ∃ y, P (x,y)
    let R (y : E.Out) := ∃ x, P (x,y)
    have l : D.Convex L := by
      rintro x y ⟨i,s⟩ ⟨j,g⟩ z
      exact ⟨_,h _ _ s g (z,v)⟩
    have q : E.Convex R := by
      rintro x y ⟨i,s⟩ ⟨j,g⟩ z
      exact ⟨_,h _ _ s g (w,z)⟩
    obtain ⟨_,b⟩ := (ih ⟨w,v,r⟩ l).prod (ik ⟨v,w,r⟩ q) a
    exact ⟨_,b.of_iff (fun x => (convex_prod t u P h x.1 x.2).symm)⟩

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
