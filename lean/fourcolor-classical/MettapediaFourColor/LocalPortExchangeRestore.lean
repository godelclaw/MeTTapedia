import MettapediaFourColor.LocalPortExchangeStages

/-!
# Restore the missing vertex and choose the order of exchanges
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

open Dual.Moment Shift
namespace Turn

variable {W : Type} {G : SimpleGraph W} {p : W → Ink} {m u v w i j : W}
  {a b : Ink} {B C : W → Prop}

variable (d : Contact G p m u v w a b B C)
include d

omit d in
private theorem restrict {S : W → Prop} (x : W) (h : Sealed G p S a) :
    Sealed (erase G (· = x)) p S a :=
  fun _ _ e => h e.2.2

theorem Contact.initial_step : Step (erase G (· = m)) p (first p u v a) := by
  let H := erase G (· = m)
  have both : (chains H p a).Adj u v := by
    refine ⟨⟨fun h => d.off_gap.1 (.inl h.symm),
      fun h => d.off_gap.1 (.inr h.symm),d.triangle.2.2.symm⟩,?_⟩
    rw [d.tip,d.mate,add_zero]
  have iff (i) : (chains H p a).Reachable u i ↔ segment u v i := by
    constructor
    · intro h
      rw [reachable_iff_reflTransGen] at h
      induction h with
      | refl => exact .inl rfl
      | tail _ e ih =>
        by_contra n
        exact d.pair e.1.2.2 ih n e.2
    rintro (rfl|rfl)
    · exact .rfl
    exact both.reachable
  refine ⟨a,d.basis.left,u,?_⟩
  funext i
  change change p (segment u v) a i = flip H p a u i
  simp only [change,flip,iff]

theorem Contact.ok_first : Proper (erase G (· = m)) (first p u v a) :=
  (restrict m d.pair).proper d.initial

theorem Contact.ok_next : Proper (erase G (· = m)) (next p u v a b B) :=
  (restrict m d.sealed_second).proper d.ok_first

theorem Contact.ok_third : Proper (erase G (· = m)) (third p u v a b B C) :=
  (restrict m d.sealed_last).proper d.ok_next

theorem Contact.at_gap : result p m u v a b B C m = a := by
  rw [result,changed (S := (· = m)) (show m = m from rfl),d.gap_ink,add_comm b,shift_twice]

theorem Contact.proper : Proper G (result p m u v a b B C) := by
  intro i j e
  by_cases h : i = m
  · subst i
    rw [d.at_gap,result,untouched (S := (· = m)) (show ¬ j = m from e.ne.symm)]
    exact (d.available e).symm
  by_cases k : j = m
  · subst j
    rw [d.at_gap,result,untouched (S := (· = m)) h]
    exact d.available e.symm
  rw [result,untouched (S := (· = m)) h,untouched (S := (· = m)) k]
  exact d.ok_third ⟨h,k,e⟩

theorem Contact.finish [Finite W] :
    Plan (erase G (· = m)) (first p u v a) (result p m u v a b B C) (fun _ => True) := by
  have two : Plan (erase G (· = m)) (first p u v a) (third p u v a b B C)
      (fun _ => True) := by
    apply Plan.keep ((restrict m d.sealed_second).plan d.ok_first)
      ((restrict m d.sealed_last).plan d.ok_next)
    intro i
    by_cases h : C i
    · exact .inl (untouched (d.split i h))
    exact .inr (untouched h).symm
  have endOnly : Sealed (erase G (· = m)) (third p u v a b B C) (· = m) (a + b) :=
    fun _ _ e h => False.elim (e.1 h)
  apply two.keep (endOnly.plan d.ok_third)
  intro i
  by_cases h : i = m
  · subst i
    exact .inl (d.gap_ink.trans (d.gap.symm.trans (untouched d.off_gap.1).symm))
  exact .inr (untouched (S := (· = m)) h).symm

theorem Contact.one_repeat [Finite W] :
    Plan (erase G (· = m)) p (result p m u v a b B C) (· ≠ u) := by
  have turn := (restrict m d.pair).plan d.initial
  refine turn.join d.finish (fun _ _ => ⟨trivial,trivial⟩) ?_
  intro i n
  by_cases eq : i = v
  · subst i
    have non : v ≠ m := fun e => d.off_gap.1 (.inr e.symm)
    have no : ¬C v := fun h => d.last_off _ h (.inr rfl)
    right
    rw [result,untouched (S := (· = m)) non,third,untouched no,next,untouched d.apart]
    rfl
  exact .inl (untouched (show ¬segment u v i from not_or.mpr ⟨n,eq⟩))

end Turn

end
end FourColor.Augment.Local.Port.Vertex.Exchange
