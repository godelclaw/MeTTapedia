import Mettapedia.Combinatorics.WitnessRigidity.SchurSquareTarget

/-!
# A separating factor adds an independent position
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

omit [Fintype I] in
theorem eliminate (d : Detect A ∅ i)
    (units : ∀ j ∈ s, ∃ y ∈ cut A (s.erase j), y j = 1 ∧ y i = 0) : Detect A s i := by
  induction s using Finset.induction_on with
  | empty => exact d
  | @insert j s no ih =>
    obtain ⟨x,hx,nx⟩ := ih (fun k hk => by
      obtain ⟨y,hy,r⟩ := units k (mem_insert_of_mem hk)
      exact ⟨y,cut_anti _ (erase_subset_erase _ (subset_insert _ _)) hy,r⟩)
    obtain ⟨y,hy,one,z⟩ := units _ (mem_insert_self _ _)
    rw [erase_insert no] at hy
    refine ⟨x - x j • y,?_,by simpa [z] using nx⟩
    rw [cut_insert]
    exact mem_cut.mpr ⟨sub_mem hx ((cut A s).smul_mem _ hy),by simp [one]⟩

theorem Free.product_gain (h : Free A s) (d : Detect A ∅ i) (e : Detect B ∅ i)
    (sep : ∀ j ∈ s, Detect B {j} i) : Detect (A*B) s i := by
  by_contra no
  have g : Detect A s i := by
    refine eliminate d fun j hj => ?_
    obtain ⟨y,hy,one⟩ := (h.pick hj).unit
    refine ⟨y,hy,one,?_⟩
    by_contra ne
    apply no
    have k : Detect A (s.erase j) i := ⟨y,hy,ne⟩
    simpa only [union_comm _ ({j} : Finset I),singleton_union,insert_erase hj] using k.mul (sep j hj)
  exact no (by simpa only [union_empty] using g.mul e)

theorem Free.expand (h : Free A s) (a : Full A) (b : Full B)
    (sep : ∀ j ∈ s, Detect B {j} i) : Free (A*B) (Insert.insert i s) := by
  apply Free.insert _ (h.product_gain (full_detect a i) (full_detect b i) sep)
  apply le_antisymm (dim_card _ _)
  rw [← h,mul_comm]
  exact dim_product b _ _

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
