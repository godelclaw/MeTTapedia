import MettapediaFourColor.LocalPortExchangeJoined

/-!
# Testing all disjoint pairs by two canonical components
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

open Dual.Moment
namespace Twin

variable {W : Type} {G : SimpleGraph W} {p q : W → Ink} {x y i j : W} {a b : Ink}
  {X Y : W → Prop}

/-- The component of x, with only the opposite endpoint removed. -/
def patch (G : SimpleGraph W) (p : W → Ink) (x y : W) (a : Ink) :=
  (chains (erase G (· = y)) p a).Reachable x

def Collision (G : SimpleGraph W) (p : W → Ink) (x y : W) (a b : Ink) :=
  (∃ i, patch G p x y a i ∧ patch G p y x b i) ∨
  (∃ i j, patch G p x y a i ∧ patch G p y x b j ∧ G.Adj i j ∧ p i + p j = a + b)

theorem tight : Sealed (erase G (· = y)) p (patch G p x y a) a :=
  fun _ _ e u v k => v (u.trans (Adj.reachable (G := chains (erase G (· = y)) p a)
    (show (chains (erase G (· = y)) p a).Adj _ _ from ⟨e,k⟩)))

theorem least (bound : Sealed (erase G (· = y)) p X a) (start : X x)
    (part : patch G p x y a i) : X i := by
  rw [patch,reachable_iff_reflTransGen] at part
  induction part with
  | refl => exact start
  | tail _ e ih => exact Classical.byContradiction fun n => bound e.1 ih n e.2

theorem precise (d : Defect G x y p) (basis : Shift.Basis a b) :
    ¬Collision G p x y a b ↔
      ∃ X Y, Pair G p x y a b X Y ∧ Clear G p a b X Y := by
  constructor
  · intro pass
    exact ⟨patch G p x y a,patch G p y x b,
      ⟨d,basis,.rfl,.rfl,fun _ u v => pass (.inl ⟨_,u,v⟩),tight,tight⟩,
      fun _ _ e u v k => pass (.inr ⟨_,_,u,v,e,k⟩)⟩
  rintro ⟨X,Y,w,openSide⟩ (⟨i,u,v⟩|⟨i,j,u,v,e,k⟩)
  · exact w.split _ (least w.left w.first u) (least w.right w.last v)
  exact openSide e (least w.left w.first u) (least w.right w.last v) k

/-- At the shared site both trails carry the defect colour. -/
theorem equal_site (d : Defect G x y p) (basis : Shift.Basis a b)
    (u : patch G p x y a i) (v : patch G p y x b i) :
    p i = p x := by
  rcases two_colours u with h|h
  · exact h
  have t := two_colours v
  rw [←d.1] at t
  exact t.resolve_right (fun k => basis.diff (add_left_cancel (h.symm.trans k)))

/-- At an edge collision the two far ends carry different noncentral
colours. In the proposed repair both would take the defect colour. -/
theorem near_edge (d : Defect G x y p) (basis : Shift.Basis a b)
    (u : patch G p x y a i) (v : patch G p y x b j) (hit : p i + p j = a + b) :
    p i = p x + a ∧ p j = p y + b := by
  have t := two_colours v
  have w := two_colours u
  rw [←d.1] at t ⊢
  rcases w with r|r <;> rcases t with s|s
  · rw [r,s,(ink_zero _ _).mpr rfl] at hit
    exact (basis.third hit.symm).elim
  · rw [r,s,←add_assoc,(ink_zero _ _).mpr rfl] at hit
    exact (basis.left (add_right_cancel hit.symm)).elim
  · rw [r,s,add_comm (p x + a),←add_assoc,(ink_zero _ _).mpr rfl,zero_add] at hit
    exact (basis.right (add_left_cancel (hit.symm.trans (add_zero _).symm))).elim
  exact ⟨r,s⟩

theorem common [Finite W] (d : Defect G x y p) (basis : Shift.Basis a b)
    (pass : ¬Collision G p x y a b) :
    ∃ q, Proper G q ∧ Plan (erase G (· = x)) p q (fun _ => True) ∧
      Plan (erase G (· = y)) p q (fun _ => True) := by
  obtain ⟨_,_,pair,good⟩ := (precise d basis).mp pass
  exact ⟨_,pair.both good⟩

end Twin

end
end FourColor.Augment.Local.Port.Vertex.Exchange
