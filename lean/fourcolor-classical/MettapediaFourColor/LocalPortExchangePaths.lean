import MettapediaFourColor.LocalPortExchangePrepare

/-!
# A single chain as an alternative to two opposite exchanges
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

/-- All three chains are actual paths on the original graph. The
defective edge has difference zero so none of them can use it. -/
def Linked (G : SimpleGraph W) (p : W → Ink) (x y : W) :=
  ∀ a : Ink, a ≠ 0 → (chains G p a).Reachable x y

theorem single [Finite W] (d : Defect G x y p) (h : ¬Linked G p x y) :
    ∃ r, Proper G r ∧ ∀ i, i = x ∨ i = y → Plan (erase G (· = i)) p r (fun _ => True) := by
  obtain ⟨c,nz,far⟩ := not_forall.mp h |>.imp fun _ k => not_imp.mp k
  let S := (chains G p c).Reachable x
  have tight : Sealed G p S c :=
    fun i j e a n eq => n (a.trans (Adj.reachable
      (show (chains G p c).Adj i j from ⟨e,eq⟩)))
  have diff : change p S c x ≠ change p S c y := by
    rw [changed (show S x from .rfl),untouched (show ¬S y from far),d.1]
    exact fun h => nz (add_left_cancel (h.trans (add_zero _).symm))
  refine ⟨change p S c,?_,?_⟩
  · intro u v e
    by_cases g : p u = p v
    · rcases d.2 e g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact diff
      exact diff.symm
    exact tight.preserves e g
  intro i side
  have small : Sealed (erase G (· = i)) p S c := fun _ _ z => tight z.2.2
  apply small.plan
  rcases side with rfl|rfl
  · exact d.outside rfl fun _ _ => rfl
  exact (turn_defect d).outside rfl fun _ _ => rfl

/-- One-sided separation and a two-sided noncollision are alternatives.
We allow any finite number of preparations of the original defect. -/
def Locked (G : SimpleGraph W) (x y : W) (p : W → Ink) :=
  ∀ q, Around G x y p q → Linked G q x y ∧
    ∀ a b, Shift.Basis a b → Collision G q x y a b

theorem route_of_free [Finite W] (d : Defect G x y p) (h : ¬Locked G x y p) :
    ∃ r, Proper G r ∧ ∀ i, i = x ∨ i = y → Route (erase G (· = i)) p r := by
  unfold Locked at h
  push Not at h
  obtain ⟨q,t,k⟩ := h
  by_cases u : Linked G q x y
  · obtain ⟨a,b,basis,pass⟩ := k u
    exact finish d ⟨_,t,a,b,basis,pass⟩
  obtain ⟨r,ok,L⟩ := single (keep d t) u
  exact ⟨_,ok,fun i side => (route d t side).trans (L i side).route⟩

end Twin

end
end FourColor.Augment.Local.Port.Vertex.Exchange
