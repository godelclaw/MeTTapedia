import Mettapedia.Combinatorics.WitnessRigidity.CycleVolumeRank

/-!
# Forcing the colours of an entire path from one known exclusion
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CycleIsolation
open Finset DynamicCover Profile ForestCut DistinctGraph CycleVolume MenuForce
open scoped Classical

variable {V : Type*} {u v w : V} {l p : List V} {x y z : V → Colour}
variable {a b : Colour}

theorem line (nd : l.Nodup) (h : (a::l.map y).IsChain (· ≠ ·)) :
    ∃ x, Avoid y x l.toFinset ∧ ∀ z, (a::l.map z).IsChain (· ≠ ·) →
      Avoid z x l.toFinset → Same z y l.toFinset := by
  induction l generalizing a with
  | nil => exact ⟨y,by simp [Avoid,Same]⟩
  | cons i l ih =>
    obtain ⟨out,good⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.isChain_cons_cons] at h
    obtain ⟨c,ok,force⟩ := force_letter (y i) a h.1.symm
    obtain ⟨x,yes,only⟩ := ih good h.2
    have ne (v) (hv : v ∈ l.toFinset) : v ≠ i := fun e => out (e ▸ List.mem_toFinset.mp hv)
    rw [List.toFinset_cons]
    refine ⟨Function.update x i c,?_,?_⟩
    · intro v hv
      rcases mem_insert.mp hv with rfl | m
      · rwa [Function.update_self]
      rw [Function.update_of_ne (ne v m)]
      exact yes v m
    intro z chain test
    rw [List.map_cons,List.isChain_cons_cons] at chain
    have eq := force (z i) chain.1.symm (by simpa using test i (mem_insert_self _ _))
    have tail : (y i::l.map z).IsChain (· ≠ ·) := eq ▸ chain.2
    have rest : Avoid z x l.toFinset := by
      intro v hv
      simpa [Function.update_of_ne (ne v hv)] using test v (mem_insert_of_mem hv)
    intro v hv
    rcases mem_insert.mp hv with rfl | m
    · exact eq
    exact only z tail rest v m

theorem forward (nd : (v::(p++[w])).Nodup) (h : ((v::p)++[w]).IsChain (Diff y))
    (ok : y v ≠ a) :
    ∃ x, Avoid y x ((v::p)++[w]).toFinset ∧ ∀ z, ((v::p)++[w]).IsChain (Diff z) →
      z v ≠ a → Avoid z x ((v::p)++[w]).toFinset → Same z y ((v::p)++[w]).toFinset := by
  have add (z) (path : ((v::p)++[w]).IsChain (Diff z)) (ne : z v ≠ a) :
      (a::((v::p)++[w]).map z).IsChain (· ≠ ·) :=
    List.isChain_cons_cons.mpr ⟨ne.symm,(List.isChain_map (R := (· ≠ ·)) _).mpr path⟩
  obtain ⟨x,diag,test⟩ := line (l := (v::p)++[w]) nd (add y h ok)
  exact ⟨x,diag,fun z path ne => test z (add z path ne)⟩

theorem backward (nd : (v::(p++[w])).Nodup) (h : ((v::p)++[w]).IsChain (Diff y))
    (ok : y w ≠ a) :
    ∃ x, Avoid y x ((v::p)++[w]).toFinset ∧ ∀ z, ((v::p)++[w]).IsChain (Diff z) →
      z w ≠ a → Avoid z x ((v::p)++[w]).toFinset → Same z y ((v::p)++[w]).toFinset := by
  have eq : ((w::p.reverse)++[v]) = ((v::p)++[w]).reverse := by simp
  have rev (z) (path : ((v::p)++[w]).IsChain (Diff z)) :
      ((w::p.reverse)++[v]).IsChain (Diff z) := by
    rw [eq]
    exact List.isChain_reverse.mpr (path.imp fun _ _ e => Ne.symm e)
  have good : ((w::p.reverse)++[v]).Nodup := by rw [eq]; exact List.nodup_reverse.mpr nd
  obtain ⟨x,yes,only⟩ := forward good (rev y h) ok
  have same : ((w::p.reverse)++[v]).toFinset = ((v::p)++[w]).toFinset := by
    rw [eq,List.toFinset_reverse]
  rw [same] at yes
  exact ⟨x,yes,fun z path ne => by simpa only [same] using only z (rev z path) ne⟩

end Mettapedia.Combinatorics.WitnessRigidity.CycleIsolation
