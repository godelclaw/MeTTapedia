import MettapediaFourColor.HexTurnReconcile

/-!
# Two disjoint connections inside each opening
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Finset
variable {V I : Type} {G : SimpleGraph V} {D : V → Prop}
  {l p q : V → F2} {a b : I → Fin 3 → V} {k u : I → Fin 3}
  {M : I → Fin 3 → Prop} {d e : I → Fin 3 → F2} {i : I} {r : Fin 3}

def Shape.permits (v : Shape) (k : Fin 3) :=
  v ≠ .twins ∨ k = 0 ∨ k = 2

def Cell (G : SimpleGraph V) (D : V → Prop) (u v : Fin 3 → V) (S : V → Prop) : Prop :=
  ∃ x y z, Tile G D x y z (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) ∧
    ∀ w, S w ↔ w = x ∨ w = y ∨ w = z

def Shape.cell (G : SimpleGraph V) (D : V → Prop) (v : Shape) (a b : Fin 3 → V)
    (S : V → Prop) : Prop :=
  match v with
  | .twins => ∃ x y, Twin G D x y (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) ∧
      ∀ w, S w ↔ w = x ∨ w = y
  | .left => Cell G D a b S
  | .right => Cell G D b a S

variable {x y : Fin 3 → V} {S : V → Prop} {shape : Shape}

/-- One or two interior sites connect the chosen ends. -/
def LinkAt (G : SimpleGraph V) (x : Fin 3 → V) (S : V → Prop) (k : Fin 3) (u v : V) :=
  S u ∧ S v ∧ G.Adj u (x k) ∧ G.Adj v (x (step k)) ∧ (u = v ∨ G.Adj u v)

def Routes (G : SimpleGraph V) (x y : Fin 3 → V) (S : V → Prop) (k : Fin 3) :=
  ∃ u v w z, LinkAt G x S k u v ∧ LinkAt G y S k w z ∧ u ≠ w ∧ u ≠ z ∧ v ≠ w ∧ v ≠ z

theorem Routes.swap (h : Routes G x y S r) : Routes G y x S r := by
  obtain ⟨u,v,w,z,s,t,a,b,c,d⟩ := h
  exact ⟨w,z,u,v,t,s,a.symm,c.symm,b.symm,d.symm⟩

theorem Cell.routes (h : Cell G D x y S) (r) : Routes G x y S r := by
  obtain ⟨u,v,w,H,m⟩ := h
  obtain ⟨uv,uw,ua,uj,uk⟩ := H.first.adj
  obtain ⟨vw,vu,vb,vk,vi⟩ := H.second.adj
  obtain ⟨wu,wv,wc,wi,wj⟩ := H.third.adj
  have a : S u := (m _).mpr (by simp)
  have b : S v := (m _).mpr (by simp)
  have c : S w := (m _).mpr (by simp)
  fin_cases r
  · exact ⟨u,v,w,w,⟨a,b,ua,vb,.inr uv⟩,⟨c,c,wi,wj,.inl rfl⟩,uw.ne,uw.ne,vw.ne,vw.ne⟩
  · exact ⟨v,w,u,u,⟨b,c,vb,wc,.inr vw⟩,⟨a,a,uj,uk,.inl rfl⟩,vu.ne,vu.ne,wu.ne,wu.ne⟩
  exact ⟨w,u,v,v,⟨c,a,wc,ua,.inr wu⟩,⟨b,b,vk,vi,.inl rfl⟩,wv.ne,wv.ne,uv.ne,uv.ne⟩

theorem Shape.cell.routes (h : shape.cell G D x y S) (r) (ok : shape.permits r) :
    Routes G x y S r := by
  cases shape with
  | left => exact Cell.routes h r
  | right => exact (Cell.routes h r).swap
  | twins =>
    obtain ⟨u,v,t,m⟩ := h
    have ne : u ≠ v := ((t.one _).mpr (.inl rfl)).ne
    have a : S u := (m _).mpr (by simp)
    have b : S v := (m _).mpr (by simp)
    rcases ok.resolve_left (not_not.mpr rfl) with rfl|rfl
    · exact ⟨u,u,v,v,⟨a,a,(t.one _).mpr (by simp),(t.one (x 1)).mpr (by simp),.inl rfl⟩,
        ⟨b,b,(t.two _).mpr (by simp),(t.two (y 1)).mpr (by simp),.inl rfl⟩,ne,ne,ne,ne⟩
    exact ⟨v,v,u,u,⟨b,b,(t.two _).mpr (by simp),(t.two (x 0)).mpr (by simp),.inl rfl⟩,
      ⟨a,a,(t.one _).mpr (by simp),(t.one (y 0)).mpr (by simp),.inl rfl⟩,
        ne.symm,ne.symm,ne.symm,ne.symm⟩

theorem Shape.cell.incidence (h : shape.cell G D x y S) :
    (∃ o, S o) ∧ ∀ o, S o → D o ∧ shape.atSite G D x y o := by
  cases shape with
  | twins =>
    obtain ⟨u,v,t,m⟩ := h
    refine ⟨⟨u,(m _).mpr (by simp)⟩,fun o a => ⟨?_,u,v,t,(m o).mp a⟩⟩
    rcases (m o).mp a with rfl|rfl
    · exact t.inside.1
    exact t.inside.2
  | left | right =>
    obtain ⟨u,v,w,t,m⟩ := h
    refine ⟨⟨u,(m _).mpr (by simp)⟩,fun o a => ⟨?_,u,v,w,t,(m o).mp a⟩⟩
    rcases (m o).mp a with rfl|rfl|rfl
    · exact t.first.inside
    · exact t.second.inside
    exact t.third.inside

end
end FourColor.HexTurn
