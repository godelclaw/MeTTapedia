import MettapediaFourColor.LocalThread

/-! Two disjoint perfect matchings supply a terminal sign witness. -/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G F H : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

theorem state_of_disjoint (g : Geometry G) (f : Full G F) (h : Full G H)
    (apart : ∀ i j, F.Adj i j → ¬H.Adj i j) :
    ∃ q, State G F q ∧ ∀ x, ¬Free F x := by
  let label := fun e => if e ∈ H.edgeSet then (1 : F2) else 0
  have one (i j k : V) (u : (G \ F).Adj i j) (v : (G \ F).Adj i k)
      (t : label s(i,j) = label s(i,k)) : j = k := by
    obtain ⟨a,d⟩ := f.hit i
    obtain ⟨b,e⟩ := h.hit i
    by_contra ne
    have q := list_three g (f.sub d) u.1 v.1 (fun t => u.2 (t ▸ d))
      (fun t => v.2 (t ▸ d)) ne b (h.sub e)
    have z : H.Adj i j ↔ H.Adj i k := by
      simp only [label,mem_edgeSet] at t
      split_ifs at t <;> simp_all
    rcases q with rfl|rfl|rfl
    · exact apart i _ d e
    · exact ne (h.unique e (z.mp e))
    exact ne (h.unique (z.mpr e) e)
  obtain ⟨q,E,b,t⟩ := signs_of_neighbours (H := G \ F)
    (fun i => (SimpleGraph.degree_instance_independent i _ _).trans (f.two g i))
    label ∅ (fun i _ => one i)
  have eq := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero b)
  refine ⟨q,⟨f.sub,f.unique,fun i j e v a => ?_⟩,fun x z => ?_⟩
  · have m := t i j ⟨e,v⟩ a
    simp [eq] at m
  obtain ⟨y,e⟩ := f.hit x
  exact z y e


end
end FourColor.Augment.Local
