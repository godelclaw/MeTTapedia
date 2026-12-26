import MettapediaFourColor.LocalPortOverlapDecrease

/-!
# Reversing the obstructed side by an interior component

Only components touching the first root are used. The order is
free. The final change is a single exchange between two proper
fields of opposite obstruction, with the six colours fixed.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Overlap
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


def Turnover (H : SimpleGraph W) (z : Fin 6 → W) (p q : W → Ink) :=
  ∃ x, H.Adj (z 0) x ∧ p x = ink 2 ∧
    (∀ i, ¬ (Vertex.chains H p (ink 3)).Reachable x (z i)) ∧
    q = Vertex.flip H p (ink 3) x

theorem turnover_proper (t : Turnover H z p q) (ok : Vertex.Proper H p) :
    Vertex.Proper H q ∧ Vertex.Step H p q ∧ p ∘ z = q ∘ z ∧ part q = part p := by
  obtain ⟨x,_,_,avoid,rfl⟩ := t
  exact ⟨Vertex.flip_proper ok,⟨ink 3,by decide +kernel,x,rfl⟩,
    funext fun i => (ite_eq_right (avoid i)).symm,stays⟩

def Change (H : SimpleGraph W) (z : Fin 6 → W) (p : W → Ink) :=
  ∃ q r, Relation.ReflTransGen (Turnover H z) p q ∧ Turnover H z q r ∧
    Vertex.Proper H q ∧ q ∘ z = meet ∧ Side H z false (low q) ∧
    Vertex.Proper H r ∧ r ∘ z = meet ∧ Side H z true (low r)

theorem transition [Finite W] (disk : PlanarCuts H z) (no : Stuck H z)
    (hp : Vertex.Proper H p) (e : p ∘ z = meet) (left : Side H z false (low p))
    (can : Viable H (move (part p) (z 0))) : Change H z p := by
  let _ := Fintype.ofFinite W
  induction p using WellFounded.induction
      (measure (fun p => (red H z p).card)).wf with
  | _ p ih =>
    obtain ⟨x,h,c⟩ := source hp e left
    let q := Vertex.flip H p (ink 3) x
    have act : Turnover H z p q := ⟨x,h,c,misses disk no hp e can h c,rfl⟩
    obtain ⟨hq,_,s,t⟩ := turnover_proper act hp
    have word := s.symm.trans e
    have right := split disk.divides no (show Viable H (low q) from ⟨q,hq,fun _ => rfl⟩)
      (alt_meet word)
    rcases right with l|r
    · have lt : (red H z q).card < (red H z p).card :=
        Finset.card_lt_card (drop hp e can h c)
      obtain ⟨u,v,path,d,w⟩ := ih q lt hq word l (by rwa [t])
      exact ⟨u,v,path.head act,d,w⟩
    exact ⟨p,q,.refl,act,hp,e,left,hq,word,r⟩

theorem begin_left [Finite W] (disk : PlanarCuts H z) (no : Stuck H z)
    (ok : Vertex.Proper H p) :
    ∃ q, Vertex.Route H p q ∧ Vertex.Proper H q ∧ q ∘ z = meet ∧ Side H z false (low q) := by
  obtain ⟨q,h,w,x⟩ := arrive disk ok (fun _ path => no _ (Vertex.route_proper ok path)) false
  have oq : Lift H (low q) q := ⟨Vertex.route_proper ok h,fun _ => rfl⟩
  have a := alt_meet w
  refine ⟨q,h,oq.1,w,(split disk.divides no ⟨q,oq⟩ a).resolve_right fun v => ?_⟩
  have side : Right H z (low q) := v.2.2
  have first := (disk.strands oq.1 (by decide +kernel : ink 2 ≠ 0) x.1 x.2).2.symm
  rw [underlying oq] at first
  have second := forces_path v.1 (a.b1.trans a.d.symm) side.1
  have le : graph H (low q) ≤ H := fun _ _ e => e.1
  obtain ⟨_,i,j⟩ := intersect disk.divides le le first second
  exact zero_ne_one (a.a.symm.trans ((mono i).trans ((mono j).symm.trans a.b1)))

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Overlap
