import MettapediaFourColor.HexTurnTwin
import MettapediaFourColor.HexTurnSwitch

/-!
# Opposite comparisons for either kind of six-site opening
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Finset
variable {V A I J : Type} {G : SimpleGraph V} {D : V → Prop}
  {l t : V → F2} {c : V → A} {a b : I → Fin 3 → V} {s : J → Fin 3 → V}

inductive Shape where
  | twins
  | left
  | right
  deriving DecidableEq

def Shape.request : Shape → F2 × F2
  | .twins => (0,0)
  | .left => (1,0)
  | .right => (0,1)

def Shape.satisfies (kind : Shape) (u v : Fin 3 → F2) :=
  match kind with
  | .twins => Meet (u 0) (u 1) (u 2) (v 0) (v 1) (v 2)
  | .left => Turn (u 0) (u 1) (u 2) (v 0) (v 1) (v 2)
  | .right => Turn (v 0) (v 1) (v 2) (u 0) (u 1) (u 2)

theorem Shape.hit (kind : Shape) (u v : Fin 3 → F2) (d : Fin 3) (r : d = 0 ∨ d = 2)
    (x : gap u d = kind.request.1) (y : gap v d = kind.request.2) : kind.satisfies u v := by
  have zero {i j : F2} : i + j = 0 → i = j :=
    fun p => add_right_cancel (p.trans (zmod2_add_self _).symm)
  cases kind <;> rcases r with rfl|rfl
  · exact .inl ⟨zero x,zero y⟩
  · exact .inr ⟨zero x,zero y⟩
  · exact .inl ⟨(f2_add_eq_one_iff_ne _ _).mp x,zero y⟩
  · exact .inr (.inr ⟨(f2_add_eq_one_iff_ne _ _).mp x,zero y⟩)
  · exact .inl ⟨(f2_add_eq_one_iff_ne _ _).mp y,zero x⟩
  exact .inr (.inr ⟨(f2_add_eq_one_iff_ne _ _).mp y,zero x⟩)

def TriangleAt (G : SimpleGraph V) (D : V → Prop) (u v : Fin 3 → V) (w : V) :=
  ∃ x y z, Tile G D x y z (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) ∧ (w = x ∨ w = y ∨ w = z)

def Shape.atSite (G : SimpleGraph V) (D : V → Prop) (kind : Shape)
    (u v : Fin 3 → V) (w : V) :=
  match kind with
  | .twins => ∃ x y, Twin G D x y (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) ∧ (w = x ∨ w = y)
  | .left => TriangleAt G D u v w
  | .right => TriangleAt G D v u w

variable {u v : Fin 3 → V} {w : V} {p : V → Paint} {kind : Shape}

def Repairs (G : SimpleGraph V) (D : V → Prop) (p : V → Paint) (w : V) :=
  ∃ q, (∀ o, ¬ D o → q o = p o) ∧ Sound G q w ∧
    ∀ o, D o → Sound G p o → Sound G q o

theorem TriangleAt.repair (h : TriangleAt G D u v w)
    (ok : Full (p (u 0)) (p (u 1)) (p (u 2)) (p (v 0)) (p (v 1)) (p (v 2))) :
    Repairs G D p w := by
  obtain ⟨x,y,z,tile,rfl|rfl|rfl⟩ := h
  · exact tile.apply ok
  · exact tile.next.apply ok.step
  exact tile.next.next.apply ok.step.step

theorem TriangleAt.read (h : TriangleAt G D u v w) (ok : Proper G p) :
    Full (p (u 0)) (p (u 1)) (p (u 2)) (p (v 0)) (p (v 1)) (p (v 2)) := by
  obtain ⟨x,y,z,h,_⟩ := h
  exact ⟨p _,p _,p _,ok _ h.first.adj.1,ok _ h.second.adj.1,ok _ h.third.adj.1,
    h.first.fits (ok _),h.second.fits (ok _),h.third.fits (ok _)⟩

def Shape.full (kind : Shape) (u v : Fin 3 → Paint) :=
  match kind with
  | .twins => Double (u 0) (u 1) (u 2) (v 0) (v 1) (v 2)
  | .left => Full (u 0) (u 1) (u 2) (v 0) (v 1) (v 2)
  | .right => Full (v 0) (v 1) (v 2) (u 0) (u 1) (u 2)

theorem Shape.atSite.repair (h : kind.atSite G D u v w)
    (ok : kind.full (p ∘ u) (p ∘ v)) : Repairs G D p w := by
  cases kind with
  | twins =>
    obtain ⟨x,y,h,t⟩ := h
    obtain ⟨q,d,e,f,g⟩ := h.apply ok
    exact ⟨q,d,by rcases t with rfl|rfl <;> assumption,g⟩
  | left => exact TriangleAt.repair h ok
  | right => exact TriangleAt.repair h ok

theorem Shape.atSite.read (h : kind.atSite G D u v w)
    (ok : Proper G p) : kind.full (p ∘ u) (p ∘ v) := by
  cases kind with
  | twins =>
    obtain ⟨x,y,h,_⟩ := h
    exact h.read (ok x) (ok y)
  | left => exact TriangleAt.read h ok
  | right => exact TriangleAt.read h ok

theorem Shape.full_iff_satisfies (alt : Alternates D l a b) (out : Outside D l t p)
    (kind : Shape) (i : I) :
    kind.full (p ∘ a i) (p ∘ b i) ↔ kind.satisfies (t ∘ a i) (t ∘ b i) := by
  have left (j) : p (a i j) = (0,t (a i j)) := by
    rw [out _ (alt i j).1,(alt i j).2.2.1]
  have right (j) : p (b i j) = (1,t (b i j)) := by
    rw [out _ (alt i j).2.1,(alt i j).2.2.2]
  cases kind <;> simp only [Shape.full,Shape.satisfies,Function.comp_apply,left,right]
  · exact double_iff zero_ne_one
  · exact full_iff zero_ne_one
  exact full_iff one_ne_zero

end
end FourColor.HexTurn
