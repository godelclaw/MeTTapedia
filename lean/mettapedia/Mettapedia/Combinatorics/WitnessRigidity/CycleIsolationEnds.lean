import Mettapedia.Combinatorics.WitnessRigidity.CycleIsolationPath

/-!
# Recover the initial colour after reading the rest of the cycle
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CycleIsolation
open Finset DynamicCover Profile ForestCut DistinctGraph CycleVolume MenuForce
open scoped Classical

variable {V : Type*} {u v w : V} {l p : List V} {x y z : V → Colour}
variable {a b : Colour}

def triple (c a b : Colour) :=
  c ≠ a ∧ c ≠ b ∧ (c = 2 → a = 0 ∧ b = 1)

theorem left {c : Colour} (h : triple c a b) (ne : c ≠ 0) : a ≠ 1 := by
  unfold triple at h
  decide +revert

theorem right {c : Colour} (h : triple c a b) (ne : c ≠ 1) : b ≠ 0 := by
  unfold triple at h
  decide +revert

def ban (c : Colour) : Colour := if c = 1 then 0 else 1

theorem self (c : Colour) : c ≠ ban c := by decide +revert

theorem identify {c d : Colour} (h : triple c a b) (g : triple d a b)
    (ne : d ≠ ban c) : d = c := by
  unfold triple at h g
  decide +revert

def Eligible (u v : V) (p : List V) (w : V) (y : V → Colour) :=
  triple (y u) (y v) (y w) ∧ ((v::p)++[w]).IsChain (Diff y)

theorem Eligible.closed (h : Eligible u v p w y) : Closed (Diff y) (u::v::(p++[w])) := by
  change (u::(((v::p)++[w])++[u])).IsChain (Diff y)
  rw [List.append_assoc,List.singleton_append]
  exact List.isChain_cons_cons.mpr
    ⟨h.1.1,List.isChain_append_cons_cons.mpr ⟨h.2,h.1.2.1.symm,by simp⟩⟩

theorem Eligible.select (nd : ((v::p)++[w]).Nodup) (h : Eligible u v p w y) :
    ∃ x, Avoid y x ((v::p)++[w]).toFinset ∧ ∀ z, Eligible u v p w z →
      z u ≠ ban (y u) → Avoid z x ((v::p)++[w]).toFinset → Same z y ((v::p)++[w]).toFinset := by
  by_cases e : y u = 1
  · have ne : y u ≠ 0 := by simp [e]
    obtain ⟨x,yes,only⟩ := forward nd h.2 (left h.1 ne)
    exact ⟨x,yes,fun z hz ok => only z hz.2 (left hz.1 (by simpa [ban,e] using ok))⟩
  obtain ⟨x,yes,only⟩ := backward nd h.2 (right h.1 e)
  exact ⟨x,yes,fun z hz ok => only z hz.2 (right hz.1 (by simpa [ban,e] using ok))⟩

theorem Eligible.isolate (nd : (u::v::(p++[w])).Nodup) (h : Eligible u v p w y) :
    ∃ x, Avoid y x (u::v::(p++[w])).toFinset ∧ ∀ z, Eligible u v p w z →
      Avoid z x (u::v::(p++[w])).toFinset → Same z y (u::v::(p++[w])).toFinset := by
  let s := ((v::p)++[w]).toFinset
  obtain ⟨fresh,good⟩ := List.nodup_cons.mp nd
  obtain ⟨x,yes,only⟩ := h.select good
  have ne (i) (hi : i ∈ s) : i ≠ u := fun eq => fresh (eq ▸ List.mem_toFinset.mp hi)
  have set : (u::v::(p++[w])).toFinset = insert u s := List.toFinset_cons
  rw [set]
  refine ⟨Function.update x u (ban (y u)),?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | m
    · rw [Function.update_self]
      exact self _
    rw [Function.update_of_ne (ne i m)]
    exact yes _ m
  intro z hz avoid
  have ok : z u ≠ ban (y u) := by simpa using avoid u (mem_insert_self _ _)
  have rest : Same z y s := only z hz ok (by
    intro i hi
    simpa [Function.update_of_ne (ne i hi)] using avoid i (mem_insert_of_mem hi))
  have g := hz.1
  rw [rest v (by simp [s]),rest w (by simp [s])] at g
  intro i hi
  rcases mem_insert.mp hi with rfl | m
  · exact identify h.1 g ok
  exact rest i m

end Mettapedia.Combinatorics.WitnessRigidity.CycleIsolation
