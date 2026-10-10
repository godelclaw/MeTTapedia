import Mettapedia.GraphTheory.FourColor.RefinedIcosahedralBelt
import Mettapedia.GraphTheory.FourColor.GoertzelV24RotationDartColoring

/-!
# Colouring a literal triangular refinement

A coarse side palette lifts to every elementary triangle. Upright triangles
retain the coarse side number; inverted triangles use its predecessor.
Interior mates therefore agree, and every boundary segment reads the same
actual coarse edge colour. This supplies growing cap interiors, but does not
assert that their palettes meet after an attachment phase changes.
-/

namespace Mettapedia.GraphTheory.FourColor.TriangularRefinementColouring

open TriangularRefinement GoertzelV24RotationDartColoring

variable {C : Type} (A : Coarse C)

/-- A joint coarse colouring, including each original edge-mate equation. -/
structure Palette where
  colour : C × Fin 3 → Color
  mate : ∀ d, colour (A.mate d) = colour d
  proper : ∀ c, Function.Injective (fun s => colour (c,s))
  nonzero : ∀ d, colour d ≠ 0

def sideCode {k : ℕ} (d : Cell.Dart k) : Fin 3 :=
  if d.1.1.1 then d.2-1 else d.2

theorem sideCode_flip {k : ℕ} (d : Cell.Dart k) :
    sideCode (TriangularCellSubdivision.flip d) = sideCode d := by
  rcases d with ⟨⟨⟨b,i,j⟩,bound⟩,s⟩
  cases b <;> fin_cases s
  all_goals simp [sideCode,TriangularCellSubdivision.flip,
    TriangularCellSubdivision.up,TriangularCellSubdivision.down]
  all_goals try split_ifs
  all_goals simp_all
  all_goals decide

theorem sideCode_injective {k : ℕ} (t : Cell.Triangle k) :
    Function.Injective (fun s => sideCode (t,s)) := by
  intro s u same
  by_cases b : t.1.1 = true
  · have eq : s-1 = u-1 := by simpa [sideCode,b] using same
    exact add_right_cancel (by simpa only [sub_eq_add_neg] using eq)
  · simpa [sideCode,b] using same

def fineColour (P : Palette A) {k : ℕ} (d : Dart C k) : Color :=
  P.colour (d.1,sideCode d.2)

theorem fineColour_mate (P : Palette A) {k : ℕ} (d : Dart C k) :
    fineColour A P (flip A d) = fineColour A P d := by
  rcases d with ⟨c,d⟩
  by_cases boundary : Cell.Boundary d
  · rw [←TriangularCellSubdivision.boundaryDart_segment d boundary]
    rw [flip_boundary]
    have codes : ∀ (s : Fin 3) (t : Fin k), sideCode (Cell.boundaryDart s t) = s := by
      intro s t
      fin_cases s <;> simp [sideCode,TriangularCellSubdivision.boundaryDart,
        TriangularCellSubdivision.up]
    simpa only [fineColour,codes,Prod.eta] using P.mate (c,d.2)
  · rw [flip_interior A c d boundary]
    simp only [fineColour,sideCode_flip]

theorem fineColour_proper (P : Palette A) {k : ℕ} {d e : Dart C k}
    (same : (d.1,d.2.1) = (e.1,e.2.1)) (different : d ≠ e) :
    fineColour A P d ≠ fineColour A P e := by
  rcases d with ⟨c,t,s⟩
  rcases e with ⟨c',t',u⟩
  rcases Prod.mk.inj same with ⟨rfl,rfl⟩
  intro colours
  have sides := sideCode_injective t (P.proper c colours)
  exact different (by simp [sides])

noncomputable section
variable [Fintype C] [DecidableEq C] {k : ℕ} [NeZero k]

/-- The lifted witness is a colouring of the computed fine edge carrier. -/
def edgeColouring (P : Palette A) : (map (k := k) A).EdgeColoring Color :=
  edgeColoringOfDartColor (map A) (fineColour A P) (fineColour_mate A P)
    (fun same different => fineColour_proper A P same different)

theorem edgeColouring_isTait (P : Palette A) :
    (map (k := k) A).IsTaitEdgeColoring (edgeColouring A P) :=
  edgeColoringOfDartColor_isTait _ _ _ _ (fun _d => P.nonzero _)

theorem edgeColouring_readback (P : Palette A) (d : Dart C k) :
    edgeColouring A P ((map A).edgeOf d) = fineColour A P d :=
  edgeColoringOfDartColor_edgeOf (map (k := k) A) (fineColour A P)
    (fineColour_mate A P)
    (fun same different => fineColour_proper A P same different) d

/-- Every ordered fine segment retains the original coarse side colour. -/
theorem boundary_readback (P : Palette A) (c : C) (s : Fin 3) (t : Fin k) :
    edgeColouring A P ((map A).edgeOf (c,Cell.boundaryDart s t)) = P.colour (c,s) := by
  rw [edgeColouring_readback]
  fin_cases s <;> simp [fineColour,sideCode,TriangularCellSubdivision.boundaryDart,
    TriangularCellSubdivision.up]

end

namespace Icosahedral

open RefinedIcosahedralBelt

private def digit (d : Fin 3) : Color :=
  if d = 0 then red else if d = 1 then blue else purple

/-- A native colouring of the twenty coarse vertices. -/
private def sides (v : CoarseVertex) : Fin 3 → Fin 3 :=
  match v.1.val,v.2.val with
  | 0,0 => ![0,1,2] | 0,1 => ![0,2,1] | 0,2 => ![2,0,1] | 0,3 => ![2,0,1]
  | 1,0 => ![2,0,1] | 1,1 => ![1,2,0] | 1,2 => ![2,0,1] | 1,3 => ![1,0,2]
  | 2,0 => ![1,0,2] | 2,1 => ![1,2,0] | 2,2 => ![2,0,1] | 2,3 => ![2,0,1]
  | 3,0 => ![2,0,1] | 3,1 => ![1,2,0] | 3,2 => ![2,1,0] | 3,3 => ![0,1,2]
  | _,0 => ![1,2,0] | _,1 => ![0,1,2] | _,2 => ![1,2,0] | _,_ => ![1,2,0]

def palette : Palette coarse where
  colour d := digit (sides d.1 d.2)
  mate := by decide +kernel
  proper := by decide +kernel
  nonzero := by decide +kernel

/-- All refinement frequencies have an explicit native source colouring.
This does not colour the phase-shortened terminal or branched surgery. -/
theorem native_source (k : ℕ) [NeZero k] :
    ∃ c : (RefinedIcosahedralBelt.map k).EdgeColoring Color,
      (RefinedIcosahedralBelt.map k).IsTaitEdgeColoring c ∧
      ∀ (v : CoarseVertex) (s : Fin 3) (t : Fin k),
        c ((RefinedIcosahedralBelt.map k).edgeOf (v,Cell.boundaryDart s t)) =
          palette.colour (v,s) :=
  ⟨edgeColouring coarse palette,edgeColouring_isTait coarse palette,
    boundary_readback coarse palette⟩

end Icosahedral
end Mettapedia.GraphTheory.FourColor.TriangularRefinementColouring
