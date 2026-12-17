import Mettapedia.Combinatorics.WitnessRigidity.OddErrors

/-!
# Exactly twenty-four false positives for two conference sections

For each of two disjoint pairs of output symbols,
count hits across both blocks modulo three. On the good
set both sums vanish. No lone bad triple can pass, and
exactly twenty-four ordered pairs of bad triples pass.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace ConferenceSection

open Observation

abbrev Two := Finset (Bool × Site)

def other : ℕ := 0x80c8d0e0d9e1e99ae2aaeb

theorem other_good {x : Finset Site} (h : table x ≠ 0) : equation other x = 0 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp (show x ∈ support by simpa [table] using h)
  rw [equation,accepted,slot_point]
  revert i
  decide +kernel

def totals (b : Bool) (x : Two) :=
  let c := if b then other else cross
  countAt c false x + countAt c true x

theorem totals_degree (b : Bool) : DegreeLE (totals b) 2 :=
  ((count_degree _ _).cost.add (count_degree _ _).cost).degree

theorem totals_valid (x) (h : copies x) : satisfies tie totals x := by
  refine ⟨(tied x).mpr fun j => (equations_good (h j)).1,?_⟩
  intro b
  cases b <;> simp only [totals,countAt,Bool.false_eq_true,ite_true,ite_false,
    cross_good (h _),other_good (h _),add_zero]

def digits (i : Fin 20) := (0x13443446671224454457 >>> (4*i.val)) % 16

def counts (i : Fin 20) : F × F := ((digits i % 3 : ℕ),(digits i / 3 : ℕ))

def values (x : Finset Site) := (equation cross x,equation other x)

theorem values_bad (i : Fin 20) : values (rejected i) = counts i := by
  rw [values,equation,equation,rejected,slot_point]
  revert i
  decide +kernel

theorem counts_ne (i : Fin 20) : counts i ≠ 0 := by revert i; decide +kernel

theorem values_good {x : Finset Site} (h : table x ≠ 0) : values x = 0 :=
  Prod.ext (cross_good h) (other_good h)

theorem values_iff {x : Finset Site} (h : diagonal x) :
    values x = 0 ↔ table x ≠ 0 := by
  refine ⟨fun e => ?_,values_good⟩
  rcases diagonal_cases h with ok|⟨i,rfl⟩
  · exact ok
  exact (counts_ne i ((values_bad i).symm.trans e)).elim

def passing : Finset (Fin 20 × Fin 20) :=
  univ.filter (fun t => counts t.1 + counts t.2 = 0)

theorem passing_card : passing.card = 24 := by decide +kernel

def wrong (t : Fin 20 × Fin 20) :=
  flatten (fun b : Bool => rejected (if b then t.2 else t.1))

theorem totals_subset : extras (satisfies tie totals) ⊆ passing.image wrong := by
  classical
  intro x hx
  obtain ⟨_,⟨lin,eq⟩,miss⟩ := mem_filter.mp hx
  have tight := (tied x).mp lin
  let y := Observation.row x
  have e : values (y false) + values (y true) = 0 := Prod.ext (eq false) (eq true)
  have both : ¬ (table (y false) ≠ 0 ∧ table (y true) ≠ 0) :=
    fun a => miss (fun j => by cases j; exact a.1; exact a.2)
  have one : table (y false) = 0 := by
    by_contra ng
    exact both ⟨ng,(values_iff (tight true)).mp (by rwa [values_good ng,zero_add] at e)⟩
  have two : table (y true) = 0 := by
    by_contra ng
    exact both ⟨(values_iff (tight false)).mp (by rwa [values_good ng,add_zero] at e),ng⟩
  obtain ⟨a,ha⟩ := (diagonal_cases (tight false)).resolve_left (not_not.mpr one)
  obtain ⟨b,hb⟩ := (diagonal_cases (tight true)).resolve_left (not_not.mpr two)
  refine mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · unfold y at e
    rwa [ha,hb,values_bad,values_bad] at e
  have ey : y = fun j : Bool => rejected (if j then b else a) := by
    funext j
    cases j
    · exact ha
    exact hb
  exact (congrArg flatten ey).symm.trans (flatten_row x)

theorem totals_sharp : (extras (satisfies tie totals)).card = 24 := by
  have h := extra_lower tie totals tie_linear totals_degree totals_valid (by simp)
  have le := (card_le_card totals_subset).trans card_image_le
  rw [passing_card] at le
  exact le_antisymm le ((show 24 = floorCount (Fintype.card Bool) by decide).le.trans h)

end ConferenceSection

end Mettapedia.Combinatorics.WitnessRigidity
