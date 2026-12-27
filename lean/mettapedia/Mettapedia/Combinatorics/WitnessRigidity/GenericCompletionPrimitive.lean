import Mettapedia.Combinatorics.WitnessRigidity.GenericCompletionExchange
import Mettapedia.Combinatorics.WitnessRigidity.GenericCompletionProfile

/-!
# A primitive family even when some maximal minors vanish

Only one nonzero minor and a spare column are needed.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GenericCompletion
open Finset Matrix MvPolynomial PrimitiveRows WideMinors
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable [Field K] {s : Finset (Fin r)} {j : Fin r → J} {D : Table r J K}

theorem directions (s : Finset (Fin r)) (D : Table r J K) :
    Directions (hybrid s D) := by
  rintro ⟨l,c⟩
  let v : J → K := fun k => if some k = c then 1 else 0
  refine ⟨C ∘ v,⟨v,rfl⟩,fun i => ?_⟩
  by_cases hi : i ∈ s
  · exact ⟨0,by funext k; simp [hybrid,hi]⟩
  by_cases h : i = l
  · subst l
    refine ⟨-X (i,c),?_⟩
    funext k
    by_cases hk : some k = c
    · subst c; simp [hybrid,hi,v]
    simp [hybrid,hi,v,hk]
  exact ⟨0,by funext k; simp [hybrid,hi,h]⟩

theorem fixed_rows (s : Finset (Fin r)) (D : Table r J K) (i : s) :
    hybrid s D i.val = C ∘ D i.val := by
  funext k
  simp [hybrid,i.property]

theorem frame (large : Large (hybrid s D)) :
    Frame (hybrid s D) s (hybrid s D) :=
  ⟨large,WideMinors.reflexive _,fun _ _ => rfl,fun i hi => ⟨D i,fixed_rows s D ⟨i,hi⟩⟩⟩

variable [Fintype J]

theorem primitive (wide : r < Fintype.card J) (large : Large (hybrid s D)) :
    PrimitiveRows.Primitive (minors (hybrid s D)) :=
  (closed wide large).primitive large (frame large) (directions s D)

theorem span (wide : r < Fintype.card J) (large : Large (hybrid s D)) :
    constants (hybrid s D) = Submodule.span K (Set.range fun i : s => D i.val) := by
  obtain ⟨w,_,hw,eq⟩ := (closed wide large).basis large (frame large)
  have f : w = fun i : s => D i.val := by
    funext i k
    exact C_injective (Labels r J) K
      (congrFun ((hw i).symm.trans (fixed_rows s D i)) k)
  rwa [f] at eq

theorem dim (wide : r < Fintype.card J) (large : Large (hybrid s D)) :
    WideMinors.count (hybrid s D) = s.card :=
  (closed wide large).count large (frame large)

theorem exact_count (wide : r < Fintype.card J) (large : Large (hybrid s D))
    (hj : Function.Injective j) :
    (minors (hybrid s D) j).support.card = profile (constants (hybrid s D)) j :=
  intrinsic (span wide large) (dim wide large) hj

end Mettapedia.Combinatorics.WitnessRigidity.GenericCompletion
