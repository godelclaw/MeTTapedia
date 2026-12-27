import MettapediaFourColor.LocalPortPipeShort

/-!
# Exact minimum width with an arbitrary number of changes

The last polygon has two phases. Switching that polygon, if needed,
costs six edges, independent of the number of joins.
-/
namespace FourColor.Augment.Local.Port.Pipe
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {f g h : Field n} {t : Column}

theorem cap_fixed (a : Legal h) (p : Part (start n 1) (start n t) h)
    (u : h.top 0 = (start n t).top 0) : h = start n t := by
  have b := start_legal n t
  have step (i : Column) (e : h.top (i-1) = (start n t).top (i-1)) :
      h.top i = (start n t).top i :=
    (a.cap i).force (b.cap i)
      (p.agree (.inr (.inr (.inr (.inl (Fin.last n,i))))) rfl) e
  have e1 := step 1 u
  have e2 := step 2 e1
  have e3 := step 3 e2
  have e4 := step 4 e3
  have e5 := step 5 e4
  apply Rows.ext_get
  rintro (i|i|i|m|m|m|i)
  any_goals exact p.agree _ rfl
  fin_cases i <;> first | exact u | exact e1 | exact e2 | exact e3 | exact e4 | exact e5

theorem cap_choice (n : ℕ) (t : Column) :
    start n 1 = start n t ∨ Atom red (start n 1) (start n t) := by
  by_cases d : (start n 1).top 0 = (start n t).top 0
  · exact .inl (cap_fixed (start_legal n 1) (fun _ => .inl rfl) d)
  right
  refine ⟨by decide,start_legal n 1,start_legal n t,?_,
    .inr (.inr (.inr (.inr (.inr (.inr 0))))),d,?_⟩
  · rintro (i|i|i|m|m|m|i)
    any_goals exact .inl rfl
    change roof t i = roof 1 i ∨ roof t i = exchangeInk red (roof 1 i)
    exact (show ∀ z l, roof z l = roof 1 l ∨ roof z l = exchangeInk red (roof 1 l)
      by decide +kernel) t i
  intro h hh r m
  exact cap_fixed hh r ((r _).resolve_left (Ne.symm m))

theorem cap_cost (n : ℕ) (t : Column) : cost (start n 1) (start n t) ≤ 6 := by
  have z {I : Type} [Fintype I] (v : I → Ink) : dist v v = 0 := by simp [dist,bit]
  rw [cost]
  simp only [start,z,Finset.sum_const_zero,add_zero,zero_add]
  revert t
  decide +kernel

def Limited (k : ℕ) (f g : Field n) := (∃ a, Atom a f g) ∧ cost f g ≤ k

theorem optimal {k : ℕ} (pos : 1 ≤ n) : (∃ h,
    Relation.ReflTransGen (Limited k) (start n 1) h ∧ Exit h) ↔ 4 * (n + 1) ≤ k := by
  constructor
  · rintro ⟨h,w,e⟩
    by_contra! less
    exact barrier (step := Limited k)
      (fun _ _ d _ => by obtain ⟨_,m⟩ := d.1; exact m.after)
      (fun _ _ d => d.2.trans_lt less) (start_legal n 1) (start_solid n 1) w e
  intro enough
  have b : Relation.ReflTransGen (Limited k) (start n 1) (start n (track n)) := by
    rcases cap_choice n (track n) with e|m
    · rw [e]
    exact .single ⟨⟨_,m⟩,(cap_cost n _).trans (by omega)⟩
  have c : Limited k (start n (track n)) (slant n) :=
    ⟨⟨_,slant_atom n⟩,by rw [slant_cost]; exact enough⟩
  have d : Limited k (slant n) (short n) :=
    ⟨⟨_,(short_exit n).1⟩,by rw [short_cost]; omega⟩
  exact ⟨_,(b.tail c).tail d,(short_exit n).2⟩

end
end FourColor.Augment.Local.Port.Pipe
