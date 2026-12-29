import MettapediaFourColor.LocalPortTripleAtlas

/-!
# A specified pentagon diagonal is equal one time in five

For a proper five-cycle using all four colours there are three singleton
positions. Exactly one diagonal is repeated. Positions 3 and 4 are both
singletons precisely when that diagonal joins 0 to 2. Otherwise exactly
one is a singleton. The pentagon moment makes the five singleton counts
equal even inside one closed family of fields.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

def avoids (w : Word 5) : ℤ := if w 0 ≠ w 2 then 1 else 0

private theorem fixed :
    ∀ x y z : Ink, let w : Word 5 := ![0, (0, 1), x, y, z]
    Proper w → Full w → 5 * avoids w + 3 * (uniqueAt w 3 + uniqueAt w 4) =
      4 + 2 * (uniqueAt w 0 + uniqueAt w 1 + uniqueAt w 2) := by
  decide +kernel

theorem diagonal {w : Word 5} (h : Proper w) (all : Full w) :
    5 * avoids w + 3 * (uniqueAt w 3 + uniqueAt w 4) =
      4 + 2 * (uniqueAt w 0 + uniqueAt w 1 + uniqueAt w 2) := by
  let t := fix (w 0) (w 1) ∘ w
  obtain ⟨ok, cov, x, y, e⟩ := fixed_word w h all
  have eq : ![0, (0, 1), t 2, t 3, t 4] = t := by
    funext j
    fin_cases j
    exacts [x.symm, y.symm, rfl, rfl, rfl]
  have f := fixed (t 2) (t 3) (t 4)
  dsimp only at f
  rw [eq] at f
  have same : avoids t = avoids w := by
    simp only [avoids, t, Function.comp_apply, ne_eq, (fix_inj _ _).eq_iff]
  have result := f ok cov
  change ∀ i, uniqueAt t i = _ at e
  simpa only [e, same] using result

variable {W : Type} {H : SimpleGraph W} {z : Fin 5 → W} {S : Finset (W → Ink)}

theorem four_fifths (disk : ∀ i, Divides H (fun j => z (j + i)))
    (cl : Closed H S) (edges : ∀ i, H.Adj (z i) (z (i + 1)))
    (all : ∀ p ∈ S, Full (p ∘ z)) :
    5 * (S.filter fun p => p (z 0) ≠ p (z 2)).card = 4 * S.card := by
  have rim (p) (hp : p ∈ S) : Proper (p ∘ z) := fun i => cl.good p hp (edges i)
  have link (i : Fin 5) : openings S z i = openings S z (i+1) := by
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
    have t := pentagon (disk i) cl r a
    change openings S l 0 = openings S l 1 at t
    rwa [e, e, zero_add, add_comm 1 i] at t
  have read := Finset.sum_congr (s₁ := S) rfl fun p hp => diagonal (rim p hp) (all p hp)
  have seen : (∑ p ∈ S, avoids (p ∘ z)) =
      ((S.filter fun p => p (z 0) ≠ p (z 2)).card : ℤ) := by
    simp only [avoids, Function.comp_apply, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, seen, Finset.sum_const, nsmul_eq_mul] at read
  have l := link 0
  have m := link 1
  have n := link 2
  have o := link 3
  change openings S z 0 = openings S z 1 at l
  change openings S z 1 = openings S z 2 at m
  change openings S z 2 = openings S z 3 at n
  change openings S z 3 = openings S z 4 at o
  unfold openings at l m n o
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
