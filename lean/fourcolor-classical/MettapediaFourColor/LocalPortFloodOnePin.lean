import MettapediaFourColor.LocalPortFloodFreeSides

/-!
# Keeping the colour of the only anchor with a surviving neighbour
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable {k : ℕ} [NeZero k] {K : Set W} {z : Fin k → W} {T : Fin k → Prop}
  {a b i : Fin k} {r s v : W} {U : Finset W} {S : Set W}

theorem FieldOn.one_pin {Y : Finset W} (field : FieldOn H Y) (sub : U ⊆ Y)
    (apart : Apart H S U) (same : ∀ i, AtRisk H S U i → i = v) :
    ∃ p, Holds H S U p := by
  obtain ⟨p,h⟩ := field
  refine ⟨fun i => if i ∈ S then p v else p i,?_,?_⟩
  · intro i j e a b
    have ne := h e (sub a) (sub b)
    by_cases u : i ∈ S
    · have off : j ∉ S := fun t => apart ⟨a,u⟩ ⟨b,t⟩ e
      simp only [ite_eq_left u,ite_eq_right off]
      rw [← same i ⟨⟨a,u⟩,j,e,b,off⟩]
      exact ne
    by_cases w : j ∈ S
    · simp only [ite_eq_right u,ite_eq_left w]
      rw [← same j ⟨⟨b,w⟩,i,e.symm,a,u⟩]
      exact ne
    simpa only [ite_eq_right u,ite_eq_right w] using ne
  intro i j u w
  simp only [ite_eq_left u,ite_eq_left w]

theorem Near.pair {j l : Fin k} (e : Near a i) (f : Near a j) (g : Near a l)
    (ne : j ≠ l) : i = j ∨ i = l := by
  rcases e with x|x <;> rcases f with y|y <;> rcases g with t|t
  all_goals first
    | exact .inl (x.symm.trans y)
    | exact .inr (x.symm.trans t)
    | exact .inl (add_right_cancel (x.trans y.symm))
    | exact .inr (add_right_cancel (x.trans t.symm))
    | exact (ne (y.symm.trans t)).elim
    | exact (ne (add_right_cancel (y.trans t.symm))).elim

variable [H.LocallyFinite] [Fintype W]

def Hot (H : SimpleGraph W) [H.LocallyFinite] (z : Fin k → W) (a : Fin k) :=
  7 ≤ H.degree (z a) ∨ ∃ w, H.Adj (z a) w ∧ w ∉ Set.range z ∧ 7 ≤ H.degree w

omit [NeZero k] [Fintype W] in
theorem Stalled.guarded (h : Stalled H (Support K z T) U)
    (gone : ∀ i, ¬T i → z i ∉ U) (cold : ¬Hot H z a) (e : H.Adj (z a) v)
    (m : Pin (watch H (Support K z T) U) U v) : v ∈ Support K z T := by
  rcases m with ⟨m,l|⟨_,off,x,y,n,f,g,d,b⟩⟩
  · exact l
  have far : v ∉ Set.range z := by
    rintro ⟨i,rfl⟩
    exact gone i (fun t => off (.inr ⟨i,t,rfl⟩)) m
  have low : H.degree v ≤ 6 := by
    by_contra! hi
    exact cold (.inr ⟨_,e,far,hi⟩)
  exact (h v m off (two low d f n.symm g (.inl b))).elim

end Flood

end
end FourColor.Augment.Local.Port.Height
