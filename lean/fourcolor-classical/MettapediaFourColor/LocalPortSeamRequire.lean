import MettapediaFourColor.LocalPortBendSurvivors

/-!
# Directed requirements for mixing complete colourings

A site taking the second colour forces the same choice at each
neighbour whose first colour would clash. Closure under these
requirements is sufficient on the entire graph. For a tight pair
every changed site therefore forces every other one, whatever
high bits were chosen.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Seam
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}
  {b c : W → F2} {i j : W}

open Bend
variable {x y k w s t : W} {a : Bool}

def Requires (H : SimpleGraph W) (p q : W → Ink) (i j : W) : Prop :=
  H.Adj i j ∧ q i = p j

def Pick (p q : W → Ink) (S : W → Prop) (i : W) := if S i then q i else p i

theorem pick_iff (hp : Vertex.Proper H p) (hq : Vertex.Proper H q) (S : W → Prop) :
    Vertex.Proper H (Pick p q S) ↔
      ∀ ⦃i j⦄, Requires H p q i j → S i → S j := by
  constructor
  · intro proper i j e si
    by_contra sj
    exact proper e.1 (by simpa only [Pick,ite_eq_left si,ite_eq_right sj] using e.2)
  intro closed i j e
  by_cases si : S i <;> by_cases sj : S j <;> simp only [Pick,si,sj,ite_true,ite_false]
  · exact hq e
  · exact fun eq => sj (closed ⟨e,eq⟩ si)
  · exact fun eq => si (closed ⟨e.symm,eq.symm⟩ sj)
  exact hp e

abbrev Route (H : SimpleGraph W) (p q : W → Ink) :=
  Relation.ReflTransGen (Requires H p q)

theorem force (l : Tight H z b c) (hp : Lift H b p) (hq : Lift H c q)
    (dx : b x ≠ c x) (dy : b y ≠ c y) : Route H p q x y := by
  let S := Route H p q x
  have good := (pick_iff hp.1 hq.1 S).mpr fun _ _ e path => path.tail e
  let d := fun i => bit (ink 2) (Pick p q S i)
  have both : Between b c d := by
    intro i
    by_cases h : S i
    · exact .inr (by simp only [d,Pick,ite_eq_left h,hq.2])
    exact .inl (by simp only [d,Pick,ite_eq_right h,hp.2])
  have change : d ≠ b := by
    have self : S x := .refl
    intro eq
    exact dx (by simpa only [d,Pick,ite_eq_left self,hq.2] using (congrFun eq x).symm)
  have same := (l.jump d both ⟨_,good,fun _ => rfl⟩).resolve_left change
  change S y
  by_contra no
  exact dy (by simpa only [d,Pick,ite_eq_right no,hp.2] using congrFun same y)

theorem missed (hp : Vertex.Proper H p) (hq : Vertex.Proper H q)
    (e : Requires H p q x y) : p x ≠ q x ∧ p y ≠ q y := by
  exact ⟨fun eq => hp e.1 (eq.trans e.2),fun eq => hq e.1 (e.2.trans eq)⟩


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Seam
