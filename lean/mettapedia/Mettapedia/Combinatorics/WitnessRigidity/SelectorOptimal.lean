import Mettapedia.Combinatorics.WitnessRigidity.SelectorLower

/-!
# Exact controls and branch count on all selector powers

The selector coordinate of each component suffices. For k components
with 2k ternary checks exactly k controls and exactly 2^k nonempty
branches are necessary and sufficient in this representation.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Syndrome

namespace Selector

variable {J : Type*} [Fintype J] [DecidableEq J] {T : Finset (J × Fin 6)}

def switches (J : Type*) [Fintype J] [DecidableEq J] :=
  (univ : Finset J).image (fun j => (j,(0:Fin 6)))

def freeBits (J : Type*) [Fintype J] [DecidableEq J] := inputs J \ switches J

theorem fixed : inputs J \ freeBits J = switches J := by
  have sub : switches J ⊆ inputs J := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    simp [inputs]
  ext x
  simp only [freeBits,mem_sdiff]
  grind

theorem size : (inputs J \ freeBits J).card = Fintype.card J := by
  rw [fixed,switches,card_image_of_injective,card_univ]
  exact fun _ _ h => congrArg Prod.fst h

theorem reduced : Reduced (code J) (inputs J) (freeBits J) col := by
  have sub : freeBits J ⊆ inputs J := sdiff_subset
  refine ⟨sub,fun _ e => (saturated.sub sub).exact sub e,?_⟩
  rintro k ⟨j,t⟩
  have control (x) (hx : x ∈ branch (code J) col (inputs J) (freeBits J) k) :
      row x j 0 = row k.1 j 0 := by
    have e := (mem_branch.mp hx).2.1
    rw [fixed] at e
    rw [← e]
    simp [row,bit,switches]
  by_cases o : t = 0
  · subst t
    exact wired_const (b := row k.1 j 0) control
  by_cases n : t = 5
  · subst t
    by_cases v : row k.1 j 0 = 0
    · refine ⟨false,.inr ⟨(j,4),by simp [freeBits,inputs,switches],?_⟩⟩
      intro x hx
      obtain ⟨eq,r⟩ := (mem_filter.mp (mem_branch.mp hx).1).2
      change row x j 5 = row x j 4
      rw [r,choice eq,control x hx,ite_eq_left v]
    refine ⟨false,.inr ⟨(j,2),by simp [freeBits,inputs,switches],?_⟩⟩
    intro x hx
    obtain ⟨eq,r⟩ := (mem_filter.mp (mem_branch.mp hx).1).2
    change row x j 5 = row x j 2
    rw [r,choice eq,control x hx,ite_eq_right v]
  exact ⟨false,.inr ⟨(j,t),by simp [freeBits,inputs,switches,n,Ne.symm o],fun _ _ => rfl⟩⟩

theorem optimal :
    ((code J).image (key col (inputs J) (freeBits J))).card = 2^Fintype.card J := by
  refine le_antisymm ?_ (many reduced)
  let D := inputs J \ freeBits J
  have le : ((code J).image (key col (inputs J) (freeBits J))).card ≤
      (projection (code J) D).card := by
    apply QuadraticCut.image_bound
    intro x hx z hz e
    exact (key_eq reduced.free hx hz).mpr e
  have sub : projection (code J) D ⊆ D.powerset := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact mem_powerset.mpr inter_subset_right
  exact le.trans ((card_le_card sub).trans (by rw [card_powerset,show D.card = _ from size]))

end Selector

end Syndrome

end Mettapedia.Combinatorics.WitnessRigidity
