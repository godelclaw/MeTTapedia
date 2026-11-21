import MettapediaFourColor.SharedPortTreeOccurrence
import MettapediaFourColor.PaletteForcing

/-!
# Outside contacts rule out the complete forced tree field

The tree's hypothetical failure propagates equalities through actual shared
outside vertices. Two common neighbours force equality within the rigid
three-colour palette; three common neighbours do so for four colours. The
result contradicts an actual outside edge. No colouring search or table
is part of this proof.
-/
namespace FourColor.SharedPortTreeCollision
open SimpleGraph TreeBoundaryRepair TreeBoundaryGraph SharedPortTreeOccurrence

abbrev Symbol := Fin 12 ⊕ V

def paletteRow : Fin 13 → Fin 3 → Symbol := ![
  ![.inl 10,.inl 11,.inl 9],
  ![.inl 9,.inl 8,.inr 8],
  ![.inl 8,.inl 7,.inr 19],
  ![.inl 7,.inl 6,.inr 19],
  ![.inl 6,.inl 5,.inl 4],
  ![.inl 5,.inr 8,.inr 39],
  ![.inl 4,.inl 1,.inl 3],
  ![.inl 1,.inl 0,.inr 28],
  ![.inl 0,.inr 39,.inr 36],
  ![.inl 3,.inl 2,.inr 25],
  ![.inl 2,.inr 19,.inr 33],
  ![.inl 10,.inr 5,.inr 34],
  ![.inl 11,.inr 7,.inr 38]]

def boundary : Finset V := {4,5,7,8,10,11,19,25,28,29,33,34,35,36,37,38,39}

def Small : Symbol → Prop
  | .inl _ => True
  | .inr v => v ∈ boundary

instance : DecidablePred Small := by rintro (i | v) <;> dsimp only [Small] <;> infer_instance

def Edge (s t : Symbol) : Prop :=
  (∃ i : Fin 13, ∃ a b : Fin 3, a ≠ b ∧ paletteRow i a = s ∧ paletteRow i b = t) ∨
    match s,t with
    | .inr v,.inr w => graph.Adj v w ∧ v ∉ cluster ∧ w ∉ cluster
    | _,_ => False

instance : DecidableRel Edge := by
  rintro (i | v) (j | w) <;> dsimp only [Edge] <;> infer_instance

theorem no_field (value : Symbol → Color) (hub : Color)
    (away : ∀ s, Small s → value s ≠ hub)
    (proper : ∀ s t, Edge s t → value s ≠ value t) : False := by
  have e0 : value (.inl 0) = value (.inr 35) :=
    PaletteForcing.pair hub _ _ _ _
      (away (.inl 0) (by decide +kernel))
      (away (.inr 35) (by decide +kernel))
      (away (.inr 36) (by decide +kernel))
      (away (.inr 39) (by decide +kernel))
      (proper (.inr 36) (.inr 39) (by decide +kernel))
      (proper (.inl 0) (.inr 36) (by decide +kernel))
      (proper (.inl 0) (.inr 39) (by decide +kernel))
      (proper (.inr 35) (.inr 36) (by decide +kernel))
      (proper (.inr 35) (.inr 39) (by decide +kernel))
  have e1 : value (.inl 10) = value (.inr 29) :=
    PaletteForcing.pair hub _ _ _ _
      (by simpa only [e0] using (away (.inl 10) (by decide +kernel)))
      (by simpa only [e0] using (away (.inr 29) (by decide +kernel)))
      (by simpa only [e0] using (away (.inr 34) (by decide +kernel)))
      (by simpa only [e0] using (away (.inr 5) (by decide +kernel)))
      (by simpa only [e0] using (proper (.inr 34) (.inr 5) (by decide +kernel)))
      (by simpa only [e0] using (proper (.inl 10) (.inr 34) (by decide +kernel)))
      (by simpa only [e0] using (proper (.inl 10) (.inr 5) (by decide +kernel)))
      (by simpa only [e0] using (proper (.inr 29) (.inr 34) (by decide +kernel)))
      (by simpa only [e0] using (proper (.inr 29) (.inr 5) (by decide +kernel)))
  have e2 : value (.inl 11) = value (.inr 37) :=
    PaletteForcing.pair hub _ _ _ _
      (by simpa only [e0, e1] using (away (.inl 11) (by decide +kernel)))
      (by simpa only [e0, e1] using (away (.inr 37) (by decide +kernel)))
      (by simpa only [e0, e1] using (away (.inr 38) (by decide +kernel)))
      (by simpa only [e0, e1] using (away (.inr 7) (by decide +kernel)))
      (by simpa only [e0, e1] using (proper (.inr 38) (.inr 7) (by decide +kernel)))
      (by simpa only [e0, e1] using (proper (.inl 11) (.inr 38) (by decide +kernel)))
      (by simpa only [e0, e1] using (proper (.inl 11) (.inr 7) (by decide +kernel)))
      (by simpa only [e0, e1] using (proper (.inr 37) (.inr 38) (by decide +kernel)))
      (by simpa only [e0, e1] using (proper (.inr 37) (.inr 7) (by decide +kernel)))
  have e3 : value (.inl 5) = value (.inr 35) :=
    PaletteForcing.pair hub _ _ _ _
      (by simpa only [e0, e1, e2] using (away (.inl 5) (by decide +kernel)))
      (by simpa only [e0, e1, e2] using (away (.inl 0) (by decide +kernel)))
      (by simpa only [e0, e1, e2] using (away (.inr 39) (by decide +kernel)))
      (by simpa only [e0, e1, e2] using (away (.inr 8) (by decide +kernel)))
      (by simpa only [e0, e1, e2] using (proper (.inr 39) (.inr 8) (by decide +kernel)))
      (by simpa only [e0, e1, e2] using (proper (.inl 5) (.inr 39) (by decide +kernel)))
      (by simpa only [e0, e1, e2] using (proper (.inl 5) (.inr 8) (by decide +kernel)))
      (by simpa only [e0, e1, e2] using (proper (.inr 35) (.inr 39) (by decide +kernel)))
      (by simpa only [e0, e1, e2] using (proper (.inr 35) (.inr 8) (by decide +kernel)))
  have e4 : value (.inl 1) = value (.inl 6) :=
    PaletteForcing.pair hub _ _ _ _
      (by simpa only [e0, e1, e2, e3] using (away (.inl 1) (by decide +kernel)))
      (by simpa only [e0, e1, e2, e3] using (away (.inl 6) (by decide +kernel)))
      (by simpa only [e0, e1, e2, e3] using (away (.inl 4) (by decide +kernel)))
      (by simpa only [e0, e1, e2, e3] using (away (.inl 0) (by decide +kernel)))
      (by simpa only [e0, e1, e2, e3] using (proper (.inl 4) (.inl 5) (by decide +kernel)))
      (by simpa only [e0, e1, e2, e3] using (proper (.inl 1) (.inl 4) (by decide +kernel)))
      (by simpa only [e0, e1, e2, e3] using (proper (.inl 1) (.inl 0) (by decide +kernel)))
      (by simpa only [e0, e1, e2, e3] using (proper (.inl 6) (.inl 4) (by decide +kernel)))
      (by simpa only [e0, e1, e2, e3] using (proper (.inl 6) (.inl 5) (by decide +kernel)))
  have e5 : value (.inl 3) = value (.inr 35) :=
    PaletteForcing.pair hub _ _ _ _
      (by simpa only [e0, e1, e2, e3, e4] using (away (.inl 3) (by decide +kernel)))
      (by simpa only [e0, e1, e2, e3, e4] using (away (.inl 0) (by decide +kernel)))
      (by simpa only [e0, e1, e2, e3, e4] using (away (.inl 4) (by decide +kernel)))
      (by simpa only [e0, e1, e2, e3, e4] using (away (.inl 1) (by decide +kernel)))
      (by simpa only [e0, e1, e2, e3, e4] using (proper (.inl 4) (.inl 6) (by decide +kernel)))
      (by simpa only [e0, e1, e2, e3, e4] using (proper (.inl 3) (.inl 4) (by decide +kernel)))
      (by simpa only [e0, e1, e2, e3, e4] using (proper (.inl 3) (.inl 1) (by decide +kernel)))
      (by simpa only [e0, e1, e2, e3, e4] using (proper (.inl 5) (.inl 4) (by decide +kernel)))
      (by simpa only [e0, e1, e2, e3, e4] using (proper (.inl 5) (.inl 6) (by decide +kernel)))
  have e6 : value (.inl 2) = value (.inr 28) :=
    PaletteForcing.pair hub _ _ _ _
      (by simpa only [e0, e1, e2, e3, e4, e5] using (away (.inl 2) (by decide +kernel)))
      (by simpa only [e0, e1, e2, e3, e4, e5] using (away (.inr 28) (by decide +kernel)))
      (by simpa only [e0, e1, e2, e3, e4, e5] using (away (.inr 25) (by decide +kernel)))
      (by simpa only [e0, e1, e2, e3, e4, e5] using (away (.inl 0) (by decide +kernel)))
      (by simpa only [e0, e1, e2, e3, e4, e5] using (proper (.inr 25) (.inl 3) (by decide +kernel)))
      (by simpa only [e0, e1, e2, e3, e4, e5] using (proper (.inl 2) (.inr 25) (by decide +kernel)))
      (by simpa only [e0, e1, e2, e3, e4, e5] using (proper (.inl 2) (.inl 3) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5] using
          (proper (.inr 28) (.inr 25) (by decide +kernel)))
      (by simpa only [e0, e1, e2, e3, e4, e5] using (proper (.inr 28) (.inl 0) (by decide +kernel)))
  have e7 : value (.inl 4) = value (.inr 28) :=
    PaletteForcing.pair hub _ _ _ _
      (by simpa only [e0, e1, e2, e3, e4, e5, e6] using (away (.inl 4) (by decide +kernel)))
      (by simpa only [e0, e1, e2, e3, e4, e5, e6] using (away (.inl 2) (by decide +kernel)))
      (by simpa only [e0, e1, e2, e3, e4, e5, e6] using (away (.inl 1) (by decide +kernel)))
      (by simpa only [e0, e1, e2, e3, e4, e5, e6] using (away (.inl 0) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6] using
          (proper (.inl 1) (.inl 3) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6] using
          (proper (.inl 4) (.inl 6) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6] using
          (proper (.inl 4) (.inl 3) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6] using
          (proper (.inr 28) (.inl 1) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6] using
          (proper (.inl 2) (.inl 3) (by decide +kernel)))
  have e8 : value (.inl 6) = value (.inl 8) :=
    PaletteForcing.pair hub _ _ _ _
      (by simpa only [e0, e1, e2, e3, e4, e5, e6, e7] using (away (.inl 1) (by decide +kernel)))
      (by simpa only [e0, e1, e2, e3, e4, e5, e6, e7] using (away (.inl 8) (by decide +kernel)))
      (by simpa only [e0, e1, e2, e3, e4, e5, e6, e7] using (away (.inl 7) (by decide +kernel)))
      (by simpa only [e0, e1, e2, e3, e4, e5, e6, e7] using (away (.inr 19) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7] using
          (proper (.inl 7) (.inr 19) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7] using
          (proper (.inl 6) (.inl 7) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7] using
          (proper (.inl 6) (.inr 19) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7] using
          (proper (.inl 8) (.inl 7) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7] using
          (proper (.inl 8) (.inr 19) (by decide +kernel)))
  have e9 : value (.inl 7) = value (.inr 28) :=
    PaletteForcing.pair hub _ _ _ _
      (by simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8] using (away (.inl 7) (by decide +kernel)))
      (by simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8] using (away (.inl 2) (by decide +kernel)))
      (by simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8] using (away (.inl 1) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8] using
          (away (.inr 19) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8] using
          (proper (.inl 8) (.inr 19) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8] using
          (proper (.inl 7) (.inl 8) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8] using
          (proper (.inl 7) (.inr 19) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8] using
          (proper (.inl 4) (.inl 6) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8] using
          (proper (.inl 2) (.inr 19) (by decide +kernel)))
  have e10 : value (.inl 8) = value (.inr 25) :=
    PaletteForcing.pair hub _ _ _ _
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] using
          (away (.inl 1) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] using
          (away (.inr 25) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] using
          (away (.inl 2) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] using
          (away (.inl 0) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] using
          (proper (.inl 2) (.inl 3) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] using
          (proper (.inl 8) (.inl 7) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] using
          (proper (.inl 1) (.inl 3) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] using
          (proper (.inr 25) (.inl 2) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] using
          (proper (.inr 25) (.inl 3) (by decide +kernel)))
  have e11 : value (.inl 9) = value (.inr 35) :=
    PaletteForcing.pair hub _ _ _ _
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] using
          (away (.inl 9) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] using
          (away (.inl 0) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] using
          (away (.inl 1) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] using
          (away (.inr 8) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] using
          (proper (.inl 8) (.inr 8) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] using
          (proper (.inl 9) (.inl 8) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] using
          (proper (.inl 9) (.inr 8) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] using
          (proper (.inl 5) (.inl 6) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] using
          (proper (.inl 5) (.inr 8) (by decide +kernel)))
  have e12 : value (.inr 19) = value (.inr 35) :=
    PaletteForcing.pair hub _ _ _ _
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] using
          (away (.inr 19) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] using
          (away (.inl 0) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] using
          (away (.inl 1) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] using
          (away (.inl 2) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] using
          (proper (.inl 8) (.inl 7) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] using
          (proper (.inr 19) (.inl 8) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] using
          (proper (.inr 19) (.inl 7) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] using
          (proper (.inl 5) (.inl 6) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] using
          (proper (.inl 5) (.inl 4) (by decide +kernel)))
  have e13 : value (.inr 25) = value (.inr 33) :=
    PaletteForcing.pair hub _ _ _ _
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12] using
          (away (.inl 1) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12] using
          (away (.inr 33) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12] using
          (away (.inl 2) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12] using
          (away (.inl 0) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12] using
          (proper (.inl 2) (.inl 3) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12] using
          (proper (.inl 8) (.inl 7) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12] using
          (proper (.inl 8) (.inl 9) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12] using
          (proper (.inr 33) (.inl 2) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12] using
          (proper (.inr 33) (.inr 19) (by decide +kernel)))
  have e14 : value (.inr 28) = value (.inr 29) :=
    PaletteForcing.pair hub _ _ _ _
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13] using
          (away (.inl 2) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13] using
          (away (.inl 10) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13] using
          (away (.inl 1) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13] using
          (away (.inl 0) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13] using
          (proper (.inr 33) (.inr 19) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13] using
          (proper (.inl 2) (.inr 33) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13] using
          (proper (.inl 2) (.inl 3) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13] using
          (proper (.inr 29) (.inr 33) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13] using
          (proper (.inl 10) (.inl 9) (by decide +kernel)))
  have e15 : value (.inr 10) = value (.inr 35) :=
    PaletteForcing.pair hub _ _ _ _
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14] using
          (away (.inr 10) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14] using
          (away (.inl 0) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14] using
          (away (.inl 10) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14] using
          (away (.inl 11) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14] using
          (proper (.inl 10) (.inl 11) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14] using
          (proper (.inr 10) (.inr 28) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14] using
          (proper (.inr 10) (.inr 37) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14] using
          (proper (.inl 5) (.inl 4) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14] using
          (proper (.inl 9) (.inl 11) (by decide +kernel)))
  have e16 : value (.inr 29) = value (.inr 36) :=
    PaletteForcing.pair hub _ _ _ _
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15] using
          (away (.inl 10) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15] using
          (away (.inr 36) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15] using
          (away (.inl 0) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15] using
          (away (.inl 11) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15] using
          (proper (.inr 10) (.inr 37) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15] using
          (proper (.inl 2) (.inl 3) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15] using
          (proper (.inl 10) (.inl 11) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15] using
          (proper (.inr 36) (.inl 0) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15] using
          (proper (.inr 36) (.inr 37) (by decide +kernel)))
  have e17 : value (.inr 32) = value (.inr 33) :=
    PaletteForcing.triple _ _ _ _ _
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16] using
          (proper (.inr 31) (.inr 28) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16] using
          (proper (.inr 31) (.inr 4) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16] using
          (proper (.inr 29) (.inr 4) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16] using
          (proper (.inr 32) (.inr 31) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16] using
          (proper (.inr 32) (.inr 29) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16] using
          (proper (.inr 32) (.inr 4) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16] using
          (proper (.inr 25) (.inr 31) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16] using
          (proper (.inr 33) (.inr 29) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16] using
          (proper (.inr 25) (.inr 4) (by decide +kernel)))
  have e18 : value (.inr 11) = value (.inr 36) :=
    PaletteForcing.pair hub _ _ _ _
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15,
          e16, e17] using
          (away (.inr 11) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15,
          e16, e17] using
          (away (.inl 10) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15,
          e16, e17] using
          (away (.inl 1) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15,
          e16, e17] using
          (away (.inr 34) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15,
          e16, e17] using
          (proper (.inr 32) (.inr 34) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15,
          e16, e17] using
          (proper (.inr 11) (.inr 32) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15,
          e16, e17] using
          (proper (.inr 11) (.inr 34) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15,
          e16, e17] using
          (proper (.inl 2) (.inr 33) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15,
          e16, e17] using
          (proper (.inr 29) (.inr 34) (by decide +kernel)))
  have e19 : value (.inr 31) = value (.inr 33) :=
    PaletteForcing.triple _ _ _ _ _
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15,
          e16, e17, e18] using
          (proper (.inl 5) (.inl 4) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15,
          e16, e17, e18] using
          (proper (.inr 10) (.inr 41) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15,
          e16, e17, e18] using
          (proper (.inr 11) (.inr 41) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15,
          e16, e17, e18] using
          (proper (.inr 31) (.inr 10) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15,
          e16, e17, e18] using
          (proper (.inr 31) (.inr 28) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15,
          e16, e17, e18] using
          (proper (.inr 31) (.inr 41) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15,
          e16, e17, e18] using
          (proper (.inr 33) (.inr 19) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15,
          e16, e17, e18] using
          (proper (.inr 33) (.inr 29) (by decide +kernel)))
      (by
        simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15,
          e16, e17, e18] using
          (proper (.inr 32) (.inr 41) (by decide +kernel)))
  have impossible : value (.inr 33) ≠ value (.inr 33) := (by
    simpa only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16,
      e17, e18, e19] using
      (proper (.inr 32) (.inr 31) (by decide +kernel)))
  exact impossible rfl


theorem boundary_geometry : ∀ v ∈ boundary,
    v ∉ cluster ∧ ∃ u ∈ cluster, graph.Adj v u := by decide +kernel

theorem read_edge (C : occurrence.source.Coloring Color) (u v : V)
    (edge : graph.Adj u v) (outside : u ∉ cluster) :
    C (occurrence.quotient u) ≠ C (occurrence.quotient v) := by
  apply C.valid
  apply SimpleGraph.map_adj_apply' edge
  intro same
  rcases (SingleClusterQuotient.quotient_eq cluster).mp same with same | ⟨inside,_⟩
  · exact edge.ne same
  · exact outside inside

theorem noCritical (C : occurrence.source.Coloring Color) : ¬ occurrence.CriticalField C := by
  rintro ⟨x10,x11,x9,h10,h11,h9,top⟩
  rcases h9 with ⟨x8,h8,p9⟩
  rcases h8 with ⟨x7,h7,p8⟩
  rcases h7 with ⟨x6,h6,p7⟩
  rcases h6 with ⟨x5,x4,h5,h4,p6⟩
  rcases h4 with ⟨x1,x3,h1,h3,p4⟩
  rcases h1 with ⟨x0,h0,p1⟩
  rcases h3 with ⟨x2,h2,p3⟩
  let tags : Fin 12 → Color := ![x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11]
  let value (v : V) := C (occurrence.quotient v)
  let field : Symbol → Color := Sum.elim tags value
  have rows (i : Fin 13) : Apart (C none) (field (paletteRow i 0))
      (field (paletteRow i 1)) (field (paletteRow i 2)) := by
    fin_cases i
    · exact top
    · exact p9
    · exact p8
    · exact p7
    · exact p6
    · exact h5
    · exact p4
    · exact p1
    · exact h0
    · exact p3
    · exact h2
    · exact h10
    · exact h11
  have away (s : Symbol) (small : Small s) : field s ≠ C none := by
    rcases s with i | v
    · fin_cases i
      · exact h0.1
      · exact p1.1
      · exact h2.1
      · exact p3.1
      · exact p4.1
      · exact h5.1
      · exact p6.1
      · exact p7.1
      · exact p8.1
      · exact p9.1
      · exact h10.1
      · exact h11.1
    · obtain ⟨outside,u,inside,edge⟩ := boundary_geometry v small
      have proper := read_edge C v u edge outside
      rw [occurrence.quotient_inside inside] at proper
      exact proper
  have proper (s t : Symbol) (edge : Edge s t) : field s ≠ field t := by
    rcases edge with ⟨i,a,b,different,rfl,rfl⟩ | outside
    · have valid := PaletteForcing.row (C none) _ _ _ (rows i) a b different
      have read (j : Fin 3) :
          ![field (paletteRow i 0),field (paletteRow i 1),field (paletteRow i 2)] j =
            field (paletteRow i j) := by fin_cases j <;> rfl
      rwa [read a,read b] at valid
    · rcases s with i | v
      · exact outside.elim
      rcases t with j | w
      · exact outside.elim
      exact read_edge C v w outside.1 outside.2.1
  exact no_field field (C none) away proper

theorem reconstruct (C : occurrence.source.Coloring Color) :
    ∃ full : graph.Coloring Color,
      ∀ v, v ∉ occurrence.active → full v = C (occurrence.quotient v) :=
  JointTreeRepair.reconstruct_of_noCritical occurrence C (noCritical C)

end FourColor.SharedPortTreeCollision
