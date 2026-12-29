import MettapediaFourColor.LocalPortFreezeFaces

/-!
# Closing any selection of six-site sectors
-/
namespace FourColor.Augment.Local.Port.Vertex.Freeze
open SimpleGraph Relation Equiv Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Circle
variable {I : Type} [Fintype I] [DecidableEq I] {c : Circle I} {h : ℕ}
open Node
local notation "V" => Node c h

local notation "T" => Tri (c := c) (h := h)
local notation "R" => Turn (c := c) (h := h)

/-- The parts of three vertex stars looking into the same sector. -/
def Section (P : V → V → V → Prop) (s : Bool) (i : I) :=
  Along (P (top s i)) (top (!s) (c.turn (!s) i)) (c.toRight h s i) (tip s i) ∧
  Along (P (tip s i)) (top s i) (c.inner h s (i,true)) (top s (c.turn s i)) ∧
  Along (P (top s (c.turn s i))) (tip s i) (c.fromLeft h s i) (top (!s) i)

def Cross (P : V → V → V → Prop) (s : Bool) (i : I) (m : i ∈ c.marked) :=
  Along (P (centre s i m)) (tip s i)
    [top s i, centre (!s) i m, top (!s) i, top s (c.turn s i)] (tip s i)

omit [Fintype I] in
theorem split_high (P : V → V → V → Prop) (s : Bool) (i : I) :
    Along (P (top s i)) (tip s (c.turn (!s) i)) (c.inner h s (i,false)) (tip s i) ↔
    Along (P (top s i)) (tip s (c.turn (!s) i)) (c.fromLeft h s (c.turn (!s) i))
      (top (!s) (c.turn (!s) i)) ∧
    Along (P (top s i)) (top (!s) (c.turn (!s) i)) (c.toRight h s i) (tip s i) :=
  along_split _ _ _ _ _ _

theorem read_high (s : Bool) (i : I) :
    Along (R (top s i)) (tip s (c.turn (!s) i)) (c.inner h s (i,false)) (tip s i) := by
  have t := (angles (c := c) s (0 : Fin (h + 1)) (i,false)).2
  rw [inward_origin] at t
  exact t

theorem section_turns (s : Bool) (i : I) : Section R s i := by
  have l := ((split_high R _ _).mp (read_high s (c.turn s i))).1
  rw [turn_turn] at l
  have t := (angles (c := c) s (0 : Fin (h + 1)) (i,true)).2
  rw [inward_origin] at t
  exact ⟨((split_high R _ _).mp (read_high s i)).2,t,l⟩

theorem crossing (s : Bool) (i : I) (m : i ∈ c.marked) : Cross R s i m :=
  walk_star (centre_clean s i m).2 rfl

theorem unmarked (s : Bool) (i : I) (m : i ∉ c.marked) : Section T s i := by
  have a := section_turns (c := c) (h := h) s i
  have b := section_turns (c := c) (h := h) (!s) i
  simp only [Section,toRight,inner,fromLeft,dite_eq_right m,Along,Bool.not_not] at a b ⊢
  obtain ⟨f,⟨g,l⟩,k,u,v⟩ := a
  obtain ⟨j,⟨w,r⟩,z,d,e⟩ := b
  exact ⟨⟨f,e,g⟩,⟨⟨g,f,e⟩,⟨l,d,k⟩⟩,⟨k,l,d⟩,⟨u,z,r⟩,⟨v,w,j⟩⟩

theorem marked_turns (s : Bool) (i : I) (m : i ∈ c.marked) :
    Section T s i ∧ Cross T s i m := by
  have a := section_turns (c := c) (h := h) s i
  have b := section_turns (c := c) (h := h) (!s) i
  have d := crossing (c := c) (h := h) s i m
  have e := crossing (c := c) (h := h) (!s) i m
  simp only [Section,toRight,inner,fromLeft,dite_eq_left m,Cross,Along,Bool.not_not] at a b d e ⊢
  obtain ⟨⟨a₁,a₂,a₃⟩,⟨a₄,a₅⟩,a₆,a₇⟩ := a
  obtain ⟨⟨b₁,b₂,_⟩,_,_,b₇⟩ := b
  obtain ⟨d₁,d₂,d₃,d₄,d₅⟩ := d
  obtain ⟨_,e₂,e₃,e₄,_⟩ := e
  exact ⟨⟨⟨⟨a₁,b₇,e₄⟩,⟨a₂,e₃,d₂⟩,⟨a₃,d₁,a₄⟩⟩,⟨⟨a₄,a₃,d₁⟩,⟨a₅,d₅,a₆⟩⟩,
    ⟨a₆,a₅,d₅⟩,⟨a₇,d₄,b₁⟩⟩,⟨d₁,a₄,a₃⟩,⟨d₂,a₂,e₃⟩,⟨d₃,e₂,b₂⟩,⟨d₄,b₁,a₇⟩,⟨d₅,a₆,a₅⟩⟩

theorem seam (s : Bool) (i : I) : Section T s i := by
  by_cases m : i ∈ c.marked
  · exact (marked_turns s i m).1
  exact unmarked s i m

end Circle

end
end FourColor.Augment.Local.Port.Vertex.Freeze
