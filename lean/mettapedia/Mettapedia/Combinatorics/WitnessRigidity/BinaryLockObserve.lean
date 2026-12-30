import Mettapedia.Combinatorics.WitnessRigidity.BinaryLockQuota

/-!
# The cost of observing a bounded number of distinct projections
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
open Finset CrossRead Real ReadProduct FiniteCoupling SkipLaw SkipTrace SkipLoad RereadGap
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I : Type} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {K L V : Type*} [Fintype L] [Fintype K]

variable {X Y : Type*} [Fintype Y] {b r : ℕ}

def Few (R : V → Prop) (F : Finset V) (r : ℕ) :=
  (F.filter R).Nonempty ∧ (F.filter R).card ≤ r

omit [Fintype K] in
theorem one {R : V → Prop} {F : K → Finset V} {j : K} :
    Few R (F j) 1 ↔ Isolation.Success R F j := by
  constructor
  · rintro ⟨⟨z,hz⟩,hh⟩
    exact ⟨z,(mem_filter.mp hz).symm,fun y hy =>
      card_le_one.mp hh y (mem_filter.mpr hy.symm) z hz⟩
  rintro ⟨z,hz,h⟩
  exact ⟨⟨z,mem_filter.mpr hz.symm⟩,card_le_one.mpr fun y hy w hw =>
    (h y (mem_filter.mp hy).symm).trans (h w (mem_filter.mp hw).symm).symm⟩

def Load (e : Y → V) (F : Finset V) (b : ℕ) :=
  ∀ v ∈ F, (univ.filter (fun y => e y = v)).card ≤ b

theorem injective_load {e : Y → V} (he : Function.Injective e) (F : Finset V) : Load e F 1 := by
  intro v _
  exact card_le_one.mpr fun y hy z hz => he ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)

theorem lift {Z : X → Type*} {p : ∀ x, Y → Z x} {e : Y → V} {F : Finset V} {d : Y} {x : X}
    (he : Load e F b) (h : Few (fiber p e d x) F r) :
    let H := cells (p x) (fun y => e y ∈ F) (p x d)
    H.Nonempty ∧ H.card ≤ b*r := by
  let H := cells (p x) (fun y => e y ∈ F) (p x d)
  let A := F.filter (fiber p e d x)
  obtain ⟨⟨v,hv⟩,hr⟩ := h
  obtain ⟨hf,y,hy,rfl⟩ := mem_filter.mp hv
  refine ⟨⟨y,mem_cells.mpr ⟨hf,hy⟩⟩,?_⟩
  have hm : Set.MapsTo e H A := fun u hu =>
    mem_filter.mpr ⟨(mem_cells.mp hu).1,u,(mem_cells.mp hu).2,rfl⟩
  have hl (v) (hv : v ∈ A) : (H.filter (fun u => e u = v)).card ≤ b :=
    le_trans (card_le_card (filter_subset_filter _ (subset_univ _))) (he v (mem_filter.mp hv).1)
  change H.card ≤ _
  rw [card_eq_sum_card_fiberwise hm]
  exact (sum_le_sum hl).trans (by rw [sum_const,nsmul_eq_mul,mul_comm];exact Nat.mul_le_mul_left b hr)

end

end Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
