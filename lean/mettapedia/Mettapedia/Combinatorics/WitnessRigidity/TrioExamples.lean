import Mettapedia.Combinatorics.WitnessRigidity.TrioPowers

/-!
# Two quadratic maps with identical fibre sizes and different exact prices
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Trio
open Finset
open scoped Classical
open Jet Mass Tensor Minor

variable {Y : Type*} {f : Point 2 → Y}

abbrev Output := F × F × F

def row (x y : F) : Point 2 := fun i => if i = 0 then x else y
def first (x y : F) : Output := (x,x*y,0)
def second (x y : F) : Output := (x*(x-1),x*y,y*(y-1))
def observe (u : F → F → Output) (x : Point 2) := u (x 0) (x 1)

theorem row_eq (v : Point 2) (x y : F) : v = row x y ↔ v 0 = x ∧ v 1 = y :=
  ⟨fun h => by rw [h]; simp [row],fun h => agree _ _ h.1 h.2⟩

theorem seven {g : Point 2 → Y} {key : Y} (b : #(cell g key) = 3)
    (e : ∀ x y, g x ≠ key → g x = g y → x = y) : #(univ.image g) = 7 := by
  let t := (cell g key)ᶜ
  have inj : Set.InjOn g ↑t := by
    intro x h y _ l
    have q : g x ≠ key := fun p => mem_compl.mp h (in_cell.mpr p)
    exact e _ _ q l
  have n : key ∉ t.image g := by
    rintro h
    obtain ⟨x,p,v⟩ := mem_image.mp h
    exact mem_compl.mp p (in_cell.mpr v)
  have f : univ.image g = insert key (t.image g) := by
    ext z
    constructor
    · intro h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      by_cases a : g x = key
      · exact mem_insert.mpr (.inl a)
      exact mem_insert.mpr (.inr (mem_image_of_mem g (mem_compl.mpr (fun l => a (in_cell.mp l)))))
    intro i
    rcases mem_insert.mp i with w|h
    · rw [w]
      exact hits.mp (show 0 < #(cell g key) by omega)
    exact image_mono g (subset_univ t) h
  rw [f,card_insert_of_notMem n,card_image_iff.mpr inj,card_compl,
    show Fintype.card (Point 2) = 9 by simp [Point]]
  rw [b]

theorem test_first : cell (observe first) 0 = {row 0 0,row 0 1,row 0 (-1)} := by
  ext x
  simp only [in_cell,observe,mem_insert,mem_singleton,row_eq]
  exact (by decide : ∀ i j : F, first i j = 0 ↔
    i = 0 ∧ j = 0 ∨ i = 0 ∧ j = 1 ∨ i = 0 ∧ j = -1) (x 0) (x 1)

theorem test_second : cell (observe second) 0 = {row 0 0,row 0 1,row 1 0} := by
  ext x
  simp only [in_cell,observe,mem_insert,mem_singleton,row_eq]
  exact (by decide : ∀ i j : F, second i j = 0 ↔
    i = 0 ∧ j = 0 ∨ i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) (x 0) (x 1)

end Mettapedia.Combinatorics.WitnessRigidity.Trio
