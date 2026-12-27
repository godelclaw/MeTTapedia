import Mettapedia.Combinatorics.WitnessRigidity.SchurCodeKneser

/-!
# Restriction and shortening use the same rank identity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g : I → ℚ}
variable {s t u : Finset I} {i j k o : I}

def restrict (s : Finset I) : (I → ℚ) →ₗ[ℚ] (↥s → ℚ) :=
  LinearMap.funLeft ℚ ℚ (fun i : s => (i : I))

def part (A : Code I) (s : Finset I) : Code ↥s := A.map (restrict s)

def cut (A : Code I) (s : Finset I) : Code I := A ⊓ (restrict s).ker

abbrev dim (A : Code I) (s : Finset I) := Rank (part A s)

theorem mem_part {v : ↥s → ℚ} : v ∈ part A s ↔ ∃ x ∈ A, ∀ i : s, x i = v i := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,fun _ => rfl⟩
  rintro ⟨x,hx,h⟩
  exact ⟨x,hx,funext h⟩

theorem mem_cut : x ∈ cut A s ↔ x ∈ A ∧ ∀ i ∈ s, x i = 0 := by
  constructor
  · exact fun h => ⟨h.1,fun i hi => congrFun (LinearMap.mem_ker.mp h.2) ⟨i,hi⟩⟩
  exact fun h => ⟨h.1,LinearMap.mem_ker.mpr (funext fun i => h.2 i i.property)⟩

theorem cut_le (A : Code I) (s : Finset I) : cut A s ≤ A := inf_le_left

theorem cut_anti (A : Code I) (st : s ⊆ t) : cut A t ≤ cut A s := by
  intro x hx
  obtain ⟨h,z⟩ := mem_cut.mp hx
  exact mem_cut.mpr ⟨h,fun i m => z i (st m)⟩

theorem cut_cut (A : Code I) (s t : Finset I) : cut (cut A s) t = cut A (s ∪ t) := by
  ext x
  simp only [mem_cut,mem_union,or_imp,forall_and,and_assoc]

theorem cut_univ [Fintype I] (A : Code I) : cut A univ = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  exact show x = 0 from funext fun i => (mem_cut.mp hx).2 i (mem_univ i)

theorem dim_card (A : Code I) (s : Finset I) : dim A s ≤ s.card := by
  simpa only [Fintype.card_coe] using rank_le (part A s)

variable [Fintype I]

theorem short (A : Code I) (s : Finset I) : dim A s + Rank (cut A s) = Rank A :=
  image_rank (restrict s) A

theorem dim_le (A : Code I) (s : Finset I) : dim A s ≤ Rank A :=
  Nat.le.intro (short A s)

theorem dim_mono (A : Code I) (st : s ⊆ t) : dim A s ≤ dim A t := by
  have cmp := mono (cut_anti A st)
  have hs := short A s
  have ht := short A t
  omega

theorem dim_union (A : Code I) (s t : Finset I) :
    dim A (s ∪ t) = dim A s + dim (cut A s) t := by
  have h := short (cut A s) t
  rw [cut_cut] at h
  have hs := short A s
  have hu := short A (s ∪ t)
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
