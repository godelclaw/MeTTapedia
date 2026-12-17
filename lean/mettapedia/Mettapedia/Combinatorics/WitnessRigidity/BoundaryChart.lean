import Mettapedia.Combinatorics.WitnessRigidity.BoundaryRecode
import Mettapedia.Combinatorics.WitnessRigidity.LayerExchange

/-!
# All nonempty pivot cells are singletons

The cube predicted by first moments can be completed through the
empty cell by the degree-two minimum distance.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


open LayerClosure

theorem single_min (p : Pivot f Y) (w : weight f = 2^Y.card) (hy : y ⊆ Y) :
    (cell f Y y).card = 1 := by
  have pos := card_pos.mpr (p.nonempty hy)
  by_contra v
  have lt : (∑ _ ∈ Y.powerset, 1) < ∑ t ∈ Y.powerset, (cell f Y t).card :=
    sum_lt_sum (fun t ht => card_pos.mpr (p.nonempty (mem_powerset.mp ht)))
      ⟨y,mem_powerset.mpr hy,by omega⟩
  simp [sum_cell_card,w] at lt

theorem single_at (p : Pivot f Y) (w : SparseOnes f (Y.card-1))
    (hy : y ⊆ Y) (ne : y ≠ ∅) : (cell f Y y).card = 1 := by
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ne
  obtain ⟨Z,hz,eq⟩ : ∃ Z, i ∉ Z ∧ Y = insert i Z :=
    ⟨Y.erase i,notMem_erase _ _,(insert_erase (hy hi)).symm⟩
  subst Y
  have v := branch_pivot p hz true
  have eq := w i
  rw [card_insert_of_notMem hz,Nat.add_sub_cancel] at eq
  have e : y.erase i ⊆ Z := fun j hj => (mem_insert.mp (hy (mem_erase.mp hj).2)).resolve_left
    (mem_erase.mp hj).1
  have c := single_min v (le_antisymm eq v.minimum) e
  have k : cell (cut F i true f) Z (y.erase i) = cell f (insert i Z) y := by
    ext x
    by_cases h : i ∈ x
    · have a : x ∩ Z = y.erase i ↔ insert i (x ∩ Z) = y := by
        constructor
        · intro a; rw [a,insert_erase hi]
        intro a
        rw [← a,erase_insert (fun e => hz (mem_inter.mp e).2)]
      simp [cut_apply,onSide,h,inter_insert_of_mem,a]
    have n : x ∩ insert i Z ≠ y := fun v => h (mem_inter.mp (v.symm ▸ hi)).1
    simp only [mem_cell,cut_apply,ite_eq_right (show ¬ onSide i true x by simp [onSide,h])]
    simp [n]
  rwa [k] at c

theorem predictor_linear (p : Pivot f Y) (i : ι) :
    LinearForm (fun z => predict f Y i (embed Y z)) := by
  obtain ⟨a,b,e⟩ := p.predict_linear i
  refine ⟨a,fun j => b j.val,?_⟩
  intro z
  simp [e,embed]

def chart (f : Finset ι → F) (Y : Finset ι) (z : Finset Y) :=
  univ.filter (fun i => predict f Y i (embed Y z) = 1)

theorem chart_read (p : Pivot f Y) (big : 4 < 2^Y.card)
    (one : ∀ y ⊆ Y, y ≠ ∅ → (cell f Y y).card = 1) :
    AffineBits F (chart f Y) := by
  intro i
  have l := predictor_linear p i
  let a := fun z => predict f Y i (embed Y z)
  have e := SignCode.small_error (l.cost.mul (l.sub (LinearForm.const 1)).cost)
    (E := {∅}) (by simpa using big) (by
      intro z nz
      apply mem_singleton.mpr
      by_contra ne
      have sub := embed_subset Y z
      have v : embed Y z ≠ ∅ := by simpa [embed] using ne
      obtain ⟨x,hx⟩ := p.nonempty sub
      have d := p.predict_single i sub (one _ sub v) hx
      simp only [← d] at nz
      rcases bit_eq_zero_or_one F i x with h|h <;> simp [h] at nz)
  have d : (fun z => bit F i (chart f Y z)) = a := by
    ext z
    have q : a z * (a z - 1) = 0 := e z
    change (if i ∈ chart f Y z then (1:F) else 0) = a z
    have m : i ∈ chart f Y z ↔ a z = 1 := by simp [chart,a]
    rcases mul_eq_zero.mp q with t|t
    · simp [m,t]
    simp [m,sub_eq_zero.mp t]
  rw [d]
  exact l

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
