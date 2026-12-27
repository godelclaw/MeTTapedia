import MettapediaFourColor.LocalPortZigzagBinary

/-!
# A missing colour can be introduced on both caps
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Zigzag
open Rails

variable {V : Type} {G : SimpleGraph V} {k : ℕ} {C : Frame G (Fin k)}
  {w : Rails.Word (Fin k)} {a b : Colour}

/-- Both caps are read as one frame. Their two banks have disjoint interiors. -/
def Apart (C : Frame G (Fin k)) :=
  ∃ bank : V → Bool, (∀ i, bank (C.src i) = i.1) ∧
    ∀ x y, C.side x → C.side y → G.Adj x y → bank x = bank y

theorem Apart.same (p : Apart C) {f : Sym2 V → Ink} {i j}
    (h : (band C f a b).Reachable (C.src i) (C.src j)) : i.1 = j.1 := by
  obtain ⟨bank,at_port,d⟩ := p
  have fixed {x y} (e : (band C f a b).Reachable x y) : bank x = bank y := by
    obtain ⟨q⟩ := e
    induction q with
    | nil => rfl
    | cons h _ ih => exact (d _ _ h.2.1 h.2.2.1 h.1).trans ih
  rw [← at_port,← at_port]
  exact fixed h

theorem present {s : Bool} (h : 0 < number w s a) : ∃ i, w (s,i) = a := by
  obtain ⟨i,u⟩ := Finset.card_pos.mp h
  exact ⟨_,(Finset.mem_filter.mp u).2⟩

theorem absent {s : Bool} (h : number w s b = 0) (i : Fin k) : w (s,i) ≠ b :=
  fun e => Finset.notMem_empty i (Finset.card_eq_zero.mp h ▸
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i,e⟩ :
      i ∈ Finset.univ.filter fun t => w (s,t) = b) : i ∈ (∅ : Finset (Fin k)))

variable [Fintype V] [DecidableRel G.Adj]

theorem bring (g : Geometry G) (p : Apart C) (h : Supplies C w)
    (s : Bool) (n : a ≠ b) (hi : 0 < number w s a) (lo : number w s b = 0) :
    ∃ v, Supplies C v ∧ (∀ i, v (!s,i) = w (!s,i)) ∧
      ∀ d, excess v d = excess w d +
        inc (if s then a else b) (if s then b else a) d +
        inc (if s then a else b) (if s then b else a) d := by
  obtain ⟨f,t,r⟩ := h
  let x := if s then a else b
  let y := if s then b else a
  have ne : x ≠ y := by cases s <;> simp [x,y,n,Ne.symm n]
  obtain ⟨i,hi⟩ := present hi
  have pick (j : Fin k) (v : w (s,j) = a ∨ w (s,j) = b) : Plus x y w (s,j) := by
    have := v.resolve_right (absent lo j)
    cases s <;> simpa [Plus,x,y]
  have z := pick i (.inl hi)
  obtain ⟨⟨u,j⟩,diff,l,o⟩ := other g t r ne _ z
  have us : s = u := p.same l
  subst u
  have o' : w (s,j) = a ∨ w (s,j) = b := by
    cases s <;> simp only [x,y,ite_true,Bool.false_eq_true,ite_false] at o <;> tauto
  have u := pick j o'
  refine ⟨_,switch g t r z u diff l,?_,shift_charge z u diff⟩
  intro m
  cases s <;> simp [trade]

end Zigzag

end
end FourColor.Augment.Local.Port.Height
