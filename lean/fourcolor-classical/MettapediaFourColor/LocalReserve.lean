import MettapediaFourColor.LocalHistory

/-!
# One spare pair reaches any specified optimum

A slide consumes a missing edge of the target. When no free end is
available, discard a non-target edge first. That extra pair of free
vertices is permitted only at an optimum. Before the next discard the
optimum rank must have been regained.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G M N : SimpleGraph V} {p : V → F2}

theorem optimal_route (s : State G M p) (t : State G N p)
    (opt : rank N = deficit G p) (budget : rank M ≤ rank N + 2) :
    Relation.ReflTransGen (Paid (Touching G) 1) (now s,rank N) (now t,rank N) := by
  generalize eq : 2 * size (N \ M) + (if rank M = rank N then 1 else 0) = k
  induction k using Nat.strong_induction_on generalizing M with
  | h k ih =>
    have low : rank N ≤ rank M := opt.trans_le (minimum s)
    by_cases same : M = N
    · subst M; exact .refl
    rcases low.eq_or_lt with r|r
    · have no : ¬ M ≤ N := by
        intro a
        have i := size_strict (lt_of_le_of_ne a same)
        have b := count (G := G) (M := M) ⟨s.sub,s.unique⟩
        have c := count (G := G) (M := N) ⟨t.sub,t.unique⟩
        omega
      change ¬ (∀ ⦃x y⦄, M.Adj x y → N.Adj x y) at no
      push Not at no
      obtain ⟨x,y,e,h⟩ := no
      obtain ⟨B,b,le,_,d,z,keep⟩ := discard s e h t
      have u : N \ B = N \ M := by
        ext i j
        exact ⟨fun a => ⟨a.1,fun v => a.2 (keep _ _ a.1 v)⟩,
          fun a => ⟨a.1,fun v => a.2 (le v)⟩⟩
      have l : Leg (Touching G) (now s) (now b) := by
        refine ⟨_,two_touch (s.sub e) (s.sub e.symm),?_⟩
        rintro i j (⟨a,n⟩|⟨a,n⟩)
        · exact Finset.mem_insert.mpr (.inl (z _ _ a n))
        exact (n (le a)).elim
      have a : Paid (Touching G) 1 (now s,rank N) (now b,rank N) :=
        ⟨l,(min_eq_left (show rank N ≤ rank B by omega)).symm,
          show rank B ≤ rank N + 2 * 1 by omega⟩
      refine .head a (ih _ ?_ b (by omega) rfl)
      rw [u,ite_eq_right (show rank B ≠ rank N by omega)]
      rw [ite_eq_left r.symm] at eq
      omega
    obtain ⟨x,y,f,e⟩ := available r
    obtain ⟨T,a,d,c,l⟩ := slide s t f e
    have low' := opt.trans_le (minimum a)
    have step : Paid (Touching G) 1 (now s,rank N) (now a,rank N) :=
      ⟨c,(min_eq_left low').symm, d.trans budget⟩
    refine .head step (ih _ ?_ a (d.trans budget) rfl)
    split <;> omega

theorem reach_optimum (s : State G M p) (t : State G N p)
    (opt : rank N = deficit G p) :
    Buffered (Touching G) 1 (now s) (now t) := by
  obtain ⟨T,b,d,k⟩ := optimize s
  have h := k.paid 1
  change Relation.ReflTransGen _ _ (now b,rank T) at h
  rw [d,← opt] at h
  exact ⟨_,h.trans (optimal_route b t opt (by omega))⟩

theorem finish_fixed (s : State G M p) (zero : deficit G p = 0) :
    ∃ b, NeutralPath (Touching G) (now s) b ∧ value b = 0 := by
  obtain ⟨T,t,k,h⟩ := optimize s
  exact ⟨_,h,k.trans zero⟩

end
end FourColor.Augment.Local
