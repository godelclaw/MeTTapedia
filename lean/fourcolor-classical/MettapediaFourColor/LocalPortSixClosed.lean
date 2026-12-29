import MettapediaFourColor.LocalPortSixRatio

/-!
# At most one of the six spokes can stay unavailable

All counts refer to the same closed family. The neighbour counts on
either side of a missing spoke are twice each of the other three.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Hex
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {S : Finset (W → Ink)}

theorem turn (disk : ∀ i, Divides H (fun j => z (j + i)))
    (cl : Closed H S) (edges : ∀ i, H.Adj (z i) (z (i + 1)))
    (all : ∀ p ∈ S, Full (p ∘ z)) (i : Fin 6) :
    openings S z (0+i) - openings S z (3+i) =
      openings S z (2+i) - openings S z (5+i) := by
  let l := fun j => z (j+i)
  have r (p) (hp : p ∈ S) : Proper (p ∘ l) := by
    intro j
    change p (z (j+i)) ≠ p (z (j+1+i))
    rw [show j+1+i = j+i+1 by abel]
    exact cl.good p hp (edges _)
  have a (p) (hp : p ∈ S) : Full (p ∘ l) := by
    intro c
    obtain ⟨j, h⟩ := all p hp c
    exact ⟨j-i, by simpa only [l, Function.comp_apply, sub_add_cancel] using h⟩
  have e (k) : openings S l k = openings S z (k+i) := by
    unfold openings
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold uniqueAt
    have iff : (∀ j, (p ∘ l) j = (p ∘ l) k → j = k) ↔
        (∀ j, (p ∘ z) j = (p ∘ z) (k+i) → j = k+i) := by
      constructor
      · intro u j h
        have t := u (j-i) (by simpa only [l, Function.comp_apply, sub_add_cancel] using h)
        exact sub_eq_iff_eq_add.mp t
      intro u j h
      exact add_right_cancel (u (j+i) h)
    simp only [iff]
  have t := hexagon (disk i) cl r a
  change openings S l 0 - openings S l 3 = openings S l 2 - openings S l 5 at t
  rwa [e,e,e,e] at t

theorem ratio (disk : ∀ i, Divides H (fun j => z (j + i)))
    (cl : Closed H S) (edges : ∀ i, H.Adj (z i) (z (i + 1)))
    (all : ∀ p ∈ S, Full (p ∘ z)) (live : S.Nonempty)
    (miss : openings S z 0 = 0) :
    ∃ t : ℤ, 0 < t ∧ openings S z 1 = 2*t ∧ openings S z 2 = t ∧
      openings S z 3 = t ∧ openings S z 4 = t ∧ openings S z 5 = 2*t := by
  have none : ∀ p ∈ S, uniqueAt (p ∘ z) 0 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun p (_ : p ∈ S) =>
      show 0 ≤ uniqueAt (p ∘ z) 0 by unfold uniqueAt; split <;> decide)).mp miss
  have rim (p) (hp : p ∈ S) : Proper (p ∘ z) := fun i => cl.good p hp (edges i)
  have f (p) (hp : p ∈ S) := differences (rim p hp) (all p hp) (none p hp)
  have plain : Divides H z := by simpa only [add_zero] using disk 0
  have a := sum_zero plain thirds cl
  have b := sum_zero plain fourths cl
  rw [Finset.sum_congr rfl fun p hp => (f p hp).1,Finset.sum_sub_distrib] at a
  rw [Finset.sum_congr rfl fun p hp => (f p hp).2.1,Finset.sum_sub_distrib] at b
  have pos := Finset.sum_pos (fun p hp => (f p hp).2.2) live
  simp only [Finset.sum_add_distrib] at pos
  have first := hexagon plain cl rim all
  have second := turn disk cl edges all 1
  change openings S z 1 - openings S z 4 = openings S z 3 - openings S z 0 at second
  refine ⟨openings S z 2,?_⟩
  unfold openings at *
  omega

theorem two (disk : ∀ i, Divides H (fun j => z (j + i)))
    (cl : Closed H S) (edges : ∀ i, H.Adj (z i) (z (i + 1)))
    (all : ∀ p ∈ S, Full (p ∘ z)) (live : S.Nonempty)
    (i : Fin 6) (ne : i ≠ 0) :
    ∃ p ∈ S, ∃ j, (j = 0 ∨ j = i) ∧ (∀ k, p (z k) = p (z j) → k = j) := by
  by_contra fail
  have empty (j : Fin 6) (m : j = 0 ∨ j = i) : openings S z j = 0 := by
    refine Finset.sum_eq_zero fun p mp => ?_
    exact ite_eq_right fun e => fail ⟨p,mp,j,m,e⟩
  obtain ⟨t,tpos,a,b,c,d,e⟩ := ratio disk cl edges all live (empty 0 (.inl rfl))
  have k := empty i (.inr rfl)
  fin_cases i <;> first | exact ne rfl | simp only [Fin.reduceFinMk] at k; omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Hex
