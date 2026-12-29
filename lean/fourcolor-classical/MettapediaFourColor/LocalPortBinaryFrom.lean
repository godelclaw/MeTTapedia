import MettapediaFourColor.LocalPortBinaryWalk

/-!
# Forgetting the interior palette while retaining both endpoint fields
-/
namespace FourColor.Augment.Local.Port.Vertex.Binary
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

theorem gap_iff (ok : Vertex.Proper H p) (finish : Vertex.Proper H q) :
    Gap H p q ↔ Span H 0 p q := by
  constructor
  · rintro ⟨a,b,na,nb,h⟩
    refine ⟨a,b,na,nb,?_⟩
    change Fits H (bit a ∘ p) (bit b ∘ q)
    intro i j e x y
    have l : (chains H p a).Adj i j := by rw [Trail.layer ok na]; exact ⟨e,x⟩
    have r : (chains H q b).Adj i j := by rw [Trail.layer finish nb]; exact ⟨e,y⟩
    exact h e l.2 r.2
  rintro ⟨a,b,na,nb,h⟩
  refine ⟨a,b,na,nb,?_⟩
  intro i j e x y
  have l : (chains H p a).Adj i j := ⟨e,x⟩
  have r : (chains H q b).Adj i j := ⟨e,y⟩
  rw [Trail.layer ok na] at l
  rw [Trail.layer finish nb] at r
  exact (show Fits H (bit a ∘ p) (bit b ∘ q) from h) e l.2 r.2

theorem two_rounds : Rounds H 2 p q ↔ Two H p q := by
  constructor
  · rintro ⟨a,s,x,b,t,y,r⟩
    have : t = q := r
    exact ⟨a,b,s,x,this ▸ y⟩
  rintro ⟨a,b,s,x,y⟩
  exact ⟨a,s,x,b,q,y,rfl⟩

theorem Rounds.project (ok : Vertex.Proper H p) (r : Rounds H (n + 2) p q) :
    Span H n p q := by
  induction n generalizing p with
  | zero =>
    exact (gap_iff ok (r.endpoints ok)).mp (gap ok (two_rounds.mp r))
  | succ n ih =>
    obtain ⟨a,t,e,f⟩ := r
    exact (ih e.2.1 f).prepend e

end
end FourColor.Augment.Local.Port.Vertex.Binary
