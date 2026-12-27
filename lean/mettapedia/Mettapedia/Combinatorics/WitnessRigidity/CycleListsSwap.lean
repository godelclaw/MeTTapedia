import Mettapedia.Combinatorics.WitnessRigidity.CycleListsGap

/-!
# Adjacent changes cannot use the same new exclusion
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CycleLists
open Finset DynamicCover Profile MenuForce ForestCut
open scoped Classical

variable {V : Type*} {p q l t : List V} {u v w : V} {x y z : V → Colour}
variable {a b c d e : Colour}

theorem Arc.cross (h : Arc x y a l b) (k : Arc x y c l d) (ne : l ≠ []) :
    Arc x y a l d := by
  cases l with
  | nil => contradiction
  | cons i l =>
    rw [Arc] at h k ⊢
    exact ⟨h.1,h.2.1,k.2.2⟩

theorem Equal.distinct (h : Equal x z (v::u::l)) (nd : (v::u::l).Nodup)
    (diff : x v ≠ z v) (next : x u ≠ z u) (ok : RingRow x y (v::u::l)) : z v ≠ z u := by
  intro eq
  have good := (h y).mp ok
  rw [RingRow,Arc] at good ok
  obtain ⟨vx,ux,vu,path⟩ := ok
  obtain ⟨vz,uz,_,other⟩ := good
  have ux' : y u ≠ z v := by rwa [eq]
  have xv := remaining vu.symm ux' vx (Ne.symm diff) vz
  have swapped : Arc z y (y v) l (y u) := by
    by_cases ne : l = []
    · subst l
      exact vu
    have left : ¬Arc x y (y u) l (z v) :=
      fun test => h.blocked nd diff ⟨y u,ux,ux'.symm,test.can⟩
    have ht : Equal x z (u::(l++[v])) :=
      Equal.rotate (p := [v]) (l := u::l) h
    have nt : (u::(l++[v])).Nodup :=
      List.nodup_append_comm.mp (show ([v]++u::l).Nodup from nd)
    have right : ¬Arc x y (z v) l (y v) := by
      intro test
      apply ht.blocked nt next
      rw [← eq]
      exact test.can.join vx (show Can x (y v) [] (z v) from vz)
    have last := (path.swing other ux'.symm).resolve_left left
    have entry := (path.reverse.swing other.reverse vz.symm).resolve_left (by
      intro rev
      exact right (by simpa using rev.reverse))
    exact (show Arc z y (y v) l (y v) by simpa using entry.reverse).cross last ne
  apply h.symm.blocked nd diff.symm
  rw [xv]
  exact ⟨y v,by rwa [← eq],vu.symm,swapped.can⟩

end Mettapedia.Combinatorics.WitnessRigidity.CycleLists
