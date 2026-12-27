import MettapediaFourColor.LocalPortZigzagCaps

/-!
# Obtaining the same colour counts with full support
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Zigzag
open Rails

variable {V : Type} {G : SimpleGraph V} {k : ℕ} {C : Frame G (Fin k)}
  {w : Rails.Word (Fin k)} {a b : Colour}

def palette (w : Rails.Word (Fin k)) := Finset.univ.filter fun d => 0 < number w true d

theorem same {v : Rails.Word (Fin k)} {s : Bool}
    (h : ∀ i, v (s, i) = w (s, i)) (d : Colour) : number v s d = number w s d :=
  congrArg Finset.card (Finset.filter_congr fun i _ => by rw [h i])

theorem sum_colours (w : Rails.Word (Fin k)) :
    number w true 0 + number w true 1 + number w true 2 = k := by
  have t : ∑ d : Dye, number w true d = k := by
    simp only [number,Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  rwa [Fin.sum_univ_three] at t

theorem surplus (width : 5 ≤ k) (lo : number w true b = 0) :
    ∃ a : Colour, 3 ≤ number w true a := by
  by_contra! h
  have := sum_colours w
  have u := h 0
  have v := h 1
  have r := h 2
  rcases (by decide +kernel : ∀ i : Colour, i = 0 ∨ i = 1 ∨ i = 2) b with rfl|rfl|rfl <;> omega

variable [Fintype V] [DecidableRel G.Adj]

theorem improve (g : Geometry G) (p : Apart C) (h : Supplies C w)
    (bal : Rails.Balanced w) (hi : 3 ≤ number w true a) (lo : number w true b = 0) :
    ∃ u, Supplies C u ∧ Rails.Balanced u ∧ palette w ⊂ palette u := by
  have n : a ≠ b := by rintro rfl; omega
  obtain ⟨v,vh,old,m⟩ := bring g p h true n (by omega) lo
  have keep (d) : number v false d = number w true d := (same old d).trans (bal d).symm
  obtain ⟨u,uh,fresh,t⟩ := bring g p vh false n (by rw [keep]; omega) (by rw [keep,lo])
  change ∀ i, u (true,i) = v (true,i) at fresh
  have rev (d : Dye) : inc b a d = -inc a b d := by unfold inc; omega
  simp only [ite_true,Bool.false_eq_true,ite_false,rev] at m t
  refine ⟨u,uh,fun d => ?_,?_,?_⟩
  · have j := m d
    have q := t d
    have z := bal d
    unfold excess at j q
    omega
  · intro d u'
    simp only [palette,Finset.mem_filter] at u' ⊢
    rw [same fresh d]
    have j := m d
    unfold excess inc at j
    rw [keep] at j
    have z := bal d
    refine ⟨u'.1,?_⟩
    by_cases q : a = d
    · subst d; split_ifs at j <;> omega
    rw [ite_eq_right q] at j
    split_ifs at j <;> omega
  intro sub
  have here : b ∈ palette u := by
    simp only [palette,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [same fresh b]
    have j := m b
    simp only [excess,inc,n,ite_true,ite_false] at j
    rw [keep] at j
    have z := bal b
    omega
  have := (Finset.mem_filter.mp (sub here)).2
  omega

end Zigzag

end
end FourColor.Augment.Local.Port.Height
