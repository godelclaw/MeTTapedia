import MettapediaFourColor.LocalPortTripleLead

/-!
# Escape from a finite network of contacts

Every active edge can feed a fork. Both branches must lead back to
active edges, possibly different ones. One maximal opening count in
a single exterior class gives the contradiction. A directed loop of
any positive length is a special case.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Triple
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Triangle.Frame (write writes restore)
variable {W : Type} {G : SimpleGraph W} {p q : W → Ink} {x y u v s : W}
  {z : Fin 7 → W} {P : (W → Ink) → Prop}
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Wheel
variable {R : Data G} {h : W} {J Y : Fin 7 → W}
  {S : W → Prop} {r : Fin 6 → W} {e a b : G.Dart}
variable [G.LocallyFinite]

def Feeds (R : Data G) (S : W → Prop) (e a b : G.Dart) : Prop :=
  ∃ i j k, Lead R S e i ∧ Fork R S i j k ∧ Lead R S j a ∧ Lead R S k b

def Returns (R : Data G) (S : W → Prop) (A : Finset G.Dart) : Prop :=
  ∀ i ∈ A, ∃ j ∈ A, ∃ k ∈ A, Feeds R S i j k

def Rise (R : Data G) (S : W → Prop) (e a : G.Dart) := Feeds R S e a a

def Touch (S : W → Prop) (e : G.Dart) : Prop := S e.fst ∨ S e.snd

theorem Fork.touch (f : Fork R S e a b) : Touch S e := by
  cases f with
  | six _ sh => exact .inl sh
  | seven _ sh => exact .inl sh

theorem Lead.back (r : Lead R S e a) : Touch S a → Touch S e := by
  induction r with
  | refl => exact id
  | flip => exact Or.symm
  | trans _ _ x y => exact x ∘ y
  | five sh => exact fun _ => .inl sh
  | cross _ sh => exact fun _ => .inl sh
  | flank _ sh => exact fun _ => .inl sh
  | join f => exact fun _ => f.touch

theorem Feeds.entry (f : Feeds R S e a b) (d : Defect G e.fst e.snd p) :
    Vertex.Proper (erase G S) p := by
  obtain ⟨_,_,_,l,m,_⟩ := f
  rcases l.back m.touch with u|u
  · exact d.outside u (fun _ _ => rfl)
  intro i j h w
  rcases d.2 h.2.2 w with ⟨_,rfl⟩|⟨rfl,_⟩
  · exact h.2.1 u
  exact h.1 u

section Count
variable [Fintype W] [DecidableEq W]

theorem Feeds.grow (f : Feeds R S e a b) (d : Blocked R S P) :
    3 * rate P e ≤ rate P a + rate P b := by
  obtain ⟨_,_,_,l,m,n,o⟩ := f
  have x := l.compare d
  have y := m.grow d
  have z := n.compare d
  have w := o.compare d
  omega

theorem Returns.zero {A : Finset G.Dart} (net : Returns R S A) (d : Blocked R S P)
    (source : e ∈ A) : rate P e = 0 := by
  obtain ⟨i,hi,maximal⟩ := A.exists_max_image (rate P) ⟨e,source⟩
  obtain ⟨j,hj,k,hk,f⟩ := net i hi
  have u := f.grow d
  have x := maximal j hj
  have y := maximal k hk
  have z := maximal e source
  have v : 0 ≤ rate P e := nonneg
  omega

theorem increase (d : Blocked R S P) (r : Relation.TransGen (Rise R S) e a)
    (pos : 0 < rate P e) : rate P e < rate P a := by
  induction r with
  | single f =>
    have := Feeds.grow f d
    omega
  | tail _ f ih =>
    have := Feeds.grow f d
    omega

end Count

theorem Returns.colour [Finite W] (atlas : Atlas R) {A : Finset G.Dart} (net : Returns R S A)
    (source : e ∈ A) (start : Defect G e.fst e.snd p) :
    ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q := by
  classical
  let _ := Fintype.ofFinite W
  let H := erase G S
  by_contra fail
  have d : Blocked R S (Vertex.Route H p) :=
    ⟨atlas,Stable.orbit H p,fun q r ok => fail ⟨q,r,ok⟩⟩
  exact (net.zero d source).not_gt (counted.mpr ⟨p,start,.refl⟩)

theorem cycle [Finite W] (atlas : Atlas R) (r : Relation.TransGen (Rise R S) e e)
    (start : Defect G e.fst e.snd p) :
    ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q := by
  classical
  let _ := Fintype.ofFinite W
  let H := erase G S
  by_contra fail
  have d : Blocked R S (Vertex.Route H p) :=
    ⟨atlas,Stable.orbit H p,fun q t ok => fail ⟨q,t,ok⟩⟩
  exact lt_irrefl _ (increase d r (counted.mpr ⟨p,start,.refl⟩))

/-- With no return condition we still obtain a strict increase and
an actual reachable witness at one of the two destination edges. -/
theorem move [Fintype W] [DecidableEq W] (atlas : Atlas R) (f : Feeds R S e a b)
    (start : Defect G e.fst e.snd p) :
    let P := Vertex.Route (erase G S) p
    ∃ q, P q ∧ (Vertex.Proper G q ∨
      ∃ j : G.Dart, (j = a ∨ j = b) ∧ rate P e < rate P j ∧ Defect G j.fst j.snd q) := by
  let P := Vertex.Route (erase G S) p
  by_cases done : ∃ q, P q ∧ Vertex.Proper G q
  · obtain ⟨q,t,u⟩ := done
    exact ⟨q,t,.inl u⟩
  have d : Blocked R S P :=
    ⟨atlas,Stable.orbit _ _,fun q t ok => done ⟨q,t,ok⟩⟩
  have pos : 0 < rate P e := counted.mpr ⟨p,start,.refl⟩
  have grow := f.grow d
  obtain ⟨j,w,g⟩ : ∃ j : G.Dart, (j = a ∨ j = b) ∧ rate P e < rate P j := by
    by_cases h : rate P e < rate P a
    · exact ⟨a,.inl rfl,h⟩
    exact ⟨b,.inr rfl,by omega⟩
  obtain ⟨q,u,t⟩ := counted.mp (pos.trans g)
  exact ⟨q,t,.inr ⟨j,w,g,u⟩⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Triple
