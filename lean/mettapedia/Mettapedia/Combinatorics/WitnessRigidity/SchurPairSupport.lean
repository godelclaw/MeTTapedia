import Mettapedia.Combinatorics.WitnessRigidity.SchurPairRatio

/-!
# Proper subsets of a connected code lose at least one local dimension
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g w v : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

abbrev localCode (A : Code I) (s : Finset I) := cut A sᶜ
abbrev delta (A : Code I) (s : Finset I) := Rank (localCode A s)

theorem mem_local : x ∈ localCode A s ↔ x ∈ A ∧ ∀ i ∉ s, x i = 0 := by
  simp only [localCode,mem_cut,mem_compl]

theorem local_dim (A : Code I) (s : Finset I) :
    dim (localCode A s) s = delta A s := by
  apply cut_zero_of
  intro x hx
  obtain ⟨hl,inside⟩ := mem_cut.mp hx
  have outside := (mem_local.mp hl).2
  exact funext fun i => by
    by_cases h : i ∈ s
    · exact inside i h
    exact outside i h

theorem delta_le (A : Code I) (s : Finset I) : delta A s ≤ dim A s := by
  rw [← local_dim]
  exact dim_bound (cut_le A _) _

theorem delta_split (A : Code I) (s : Finset I) :
    dim A sᶜ + delta A s = Rank A := short A _

theorem stable_mask (h : dim A s ≤ delta A s) : Stable A (mask s) := by
  rw [← local_dim] at h
  have eq : part (localCode A s) s = part A s := same (map_mono (cut_le A _)) h
  intro x hx
  have mem : restrict s x ∈ part A s := ⟨x,hx,rfl⟩
  rw [← eq] at mem
  obtain ⟨y,hy,r⟩ := mem_part.mp mem
  obtain ⟨a,z⟩ := mem_local.mp hy
  convert a using 1
  funext i
  by_cases m : i ∈ s
  · rw [Pi.mul_apply,mask_on m,one_mul]
    exact (r ⟨i,m⟩).symm
  rw [Pi.mul_apply,mask_off m,zero_mul,z i m]

theorem Connected.strict (a : Connected A) (hs : s.Nonempty) (ns : sᶜ.Nonempty) :
    delta A s < dim A s := by
  by_contra! h
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,hj⟩ := ns
  have e := a _ (stable_mask h) i j
  rw [mask_on hi,mask_off (mem_compl.mp hj)] at e
  exact one_ne_zero e

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
