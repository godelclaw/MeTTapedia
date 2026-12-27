import Mettapedia.Combinatorics.WitnessRigidity.CycleIsolationWords

/-!
# An identity minor obtained by exposing the same cycle in two directions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CycleIsolation
open Finset DynamicCover Profile ForestCut DistinctGraph CycleVolume MenuForce
open scoped Classical

variable {V : Type*} {u v w : V} {l p : List V} {x y z : V → Colour}
variable {a b : Colour}

theorem distinguish {s : Finset V} (f : Family Exclusion s) {i j : f.I}
    (eq : Same (f.word i) (f.word j) s) : i = j := by
  apply (f.diag i j).mp
  intro k hk
  rw [← eq k hk]
  exact (f.diag i i).mpr rfl k hk

theorem construct (nd : (u::v::(p++[w])).Nodup) :
    ∃ f : Family Exclusion (u::v::(p++[w])).toFinset,
      f.size = total p.length ∧ ∀ i, Closed (Diff (f.word i)) (u::v::(p++[w])) := by
  have clean := (List.nodup_append.mp
    (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2).1
  choose path size good using fun i : Fin 9 =>
    along exclusion clean (frame i).2.1 (frame i).2.2
  let I := Σ i : Fin 9, (path i).I
  let word := fun z : I => fill u v w z.1 ((path z.1).word z.2)
  have ok (z : I) : Eligible u v p w (word z) :=
    fill_ok nd _ _ (good z.1 z.2)
  choose test yes only using fun z => (ok z).isolate nd
  let f : Family Exclusion (u::v::(p++[w])).toFinset := {
    I := I
    fi := inferInstance
    word := word
    test := test
    diag := by
      intro i j
      constructor
      · intro hit
        have eq := only i (word j) (ok j) hit
        obtain ⟨i,a⟩ := i
        obtain ⟨j,b⟩ := j
        obtain ⟨rfl,same⟩ := read_back nd eq
        have e : b = a := distinguish (path j) same
        subst a
        rfl
      rintro rfl
      exact yes _ }
  refine ⟨f,?_,fun i => (ok i).closed⟩
  change Fintype.card (Σ i : Fin 9, (path i).I) = _
  rw [Fintype.card_sigma,← frame_count]
  exact sum_congr rfl fun i _ => size i

theorem cycle (nd : l.Nodup) (long : 3 ≤ l.length) :
    ∃ f : Family Exclusion l.toFinset, (∀ i, Closed (Diff (f.word i)) l) ∧
      (l.length % 2 = 0 → f.size = 3 * 2^(l.length-2) + 1) ∧
      (l.length % 2 = 1 → f.size + 1 = 3 * 2^(l.length-2)) := by
  cases l with
  | nil => simp at long
  | cons u l =>
    obtain ⟨v,p,w,rfl⟩ := two_ends (l := l) (by simp at long; omega)
    obtain ⟨f,sz,good⟩ := construct nd
    have len : (u::v::(p++[w])).length = p.length + 3 := by simp
    rw [len]
    refine ⟨f,good,?_,?_⟩
    · intro h
      rw [sz,size_even _ h]
      congr
    intro h
    rw [sz,size_odd _ h]
    congr

end Mettapedia.Combinatorics.WitnessRigidity.CycleIsolation
