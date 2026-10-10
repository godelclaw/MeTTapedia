import Mettapedia.GraphTheory.FourColor.TriangularRefinement
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Coordinates of the literal refined icosahedral belt

Five coarse panels each contain a north-cap triangle, two equatorial
triangles and a south-cap triangle. The twelve side-pairing rules construct
the icosahedral triangulation. A panel's two equatorial triangles have a
rectangular fine coordinate system, with two vertices in each row and
column. The change of coordinates retains the actual triangle and side;
it does not select a colouring or assume a tube occurrence.
-/

namespace Mettapedia.GraphTheory.FourColor.RefinedIcosahedralBelt

namespace Cell
export TriangularCellSubdivision (Triangle Dart up down reverse)
end Cell

abbrev CoarseVertex := Fin 5 × Fin 4

/-- Layers 0 and 3 are polar caps; layers 1 and 2 form the belt. -/
def coarseFlip (d : CoarseVertex × Fin 3) : CoarseVertex × Fin 3 :=
  let i := d.1.1
  match d.1.2.val,d.2.val with
  | 0,0 => ((i-1,0),2)
  | 0,1 => ((i,1),2)
  | 0,2 => ((i+1,0),0)
  | 1,0 => ((i-1,2),2)
  | 1,1 => ((i,2),0)
  | 1,2 => ((i,0),1)
  | 2,0 => ((i,1),1)
  | 2,1 => ((i,3),1)
  | 2,2 => ((i+1,1),0)
  | 3,0 => ((i+1,3),2)
  | 3,1 => ((i,2),1)
  | _,_ => ((i-1,3),0)

theorem coarseFlip_involutive : ∀ d, coarseFlip (coarseFlip d) = d := by
  decide +kernel

theorem coarseFlip_separate : ∀ d, (coarseFlip d).1 ≠ d.1 := by
  decide +kernel

def coarse : TriangularRefinement.Coarse CoarseVertex where
  mate := {
    toFun := coarseFlip
    invFun := coarseFlip
    left_inv := coarseFlip_involutive
    right_inv := coarseFlip_involutive }
  involutive := coarseFlip_involutive
  separate := coarseFlip_separate
  outer := (0,0)

abbrev FineVertex (k : ℕ) := TriangularRefinement.Vertex CoarseVertex k
abbrev FineDart (k : ℕ) := TriangularRefinement.Dart CoarseVertex k

noncomputable def map (k : ℕ) [NeZero k] := TriangularRefinement.map (k := k) coarse

/-- The A triangle in a rectangular belt panel. -/
def rowA {k : ℕ} (i : Fin 5) (r s : Fin k) : FineVertex k :=
  if h : r.val+s.val < k then
    ((i,1),Cell.up k r.val s.val h)
  else
    ((i,2),Cell.down k (Cell.reverse s).val (r.val+s.val-k)
      (by simp only [TriangularCellSubdivision.reverse]; omega))

/-- The B triangle on the other side of the diagonal of the same square. -/
def rowB {k : ℕ} (i : Fin 5) (r s : Fin k) : FineVertex k :=
  if h : r.val+s.val+1 < k then
    ((i,1),Cell.down k r.val s.val h)
  else
    ((i,2),Cell.up k (Cell.reverse s).val (r.val+s.val+1-k)
      (by simp only [TriangularCellSubdivision.reverse]; omega))

def rowVertex {k : ℕ} (i : Fin 5) (r s : Fin k) (b : Bool) : FineVertex k :=
  if b then rowB i r s else rowA i r s

/-- Inverse rectangular coordinates on either equatorial triangle. -/
def beltCoordinates {k : ℕ} (top : Bool) (t : Cell.Triangle k) : Fin k × Fin k × Bool :=
  let a := t.1.2.1
  let b := t.1.2.2
  if top then
    (a,b,t.1.1)
  else if hd : t.1.1 = true then
    (⟨a.val+b.val+1,by simpa [a,b,hd] using t.2⟩,Cell.reverse a,false)
  else
    (⟨a.val+b.val,by
      have hb : t.1.1 = false := Bool.eq_false_iff.mpr hd
      simpa [a,b,hb] using t.2⟩,Cell.reverse a,true)

theorem rowA_coordinates {k : ℕ} (i : Fin 5) (r s : Fin k) :
    beltCoordinates ((rowA i r s).1.2 = 1) (rowA i r s).2 = (r,s,false) := by
  by_cases h : r.val+s.val < k
  · simp [rowA,h,beltCoordinates,Cell.up]
  · simp [rowA,h,beltCoordinates,Cell.down,TriangularCellSubdivision.reverse]
    apply And.intro
    · apply Fin.ext
      change k-1-s.val+(r.val+s.val-k)+1 = r.val
      omega
    · apply Fin.ext
      change k-1-(k-1-s.val) = s.val
      omega

theorem rowB_coordinates {k : ℕ} (i : Fin 5) (r s : Fin k) :
    beltCoordinates ((rowB i r s).1.2 = 1) (rowB i r s).2 = (r,s,true) := by
  by_cases h : r.val+s.val+1 < k
  · simp [rowB,h,beltCoordinates,Cell.down]
  · simp [rowB,h,beltCoordinates,Cell.up,TriangularCellSubdivision.reverse]
    apply And.intro
    · apply Fin.ext
      change k-1-s.val+(r.val+s.val+1-k) = r.val
      omega
    · apply Fin.ext
      change k-1-(k-1-s.val) = s.val
      omega

def decode {k : ℕ} (v : FineVertex k) : Fin 5 × Fin k × Fin k × Bool :=
  (v.1.1,beltCoordinates (v.1.2 = 1) v.2)

@[simp] theorem decode_row {k : ℕ} (i : Fin 5) (r s : Fin k) (b : Bool) :
    decode (rowVertex i r s b) = (i,r,s,b) := by
  cases b
  · change ((rowA i r s).1.1,beltCoordinates ((rowA i r s).1.2 = 1)
      (rowA i r s).2) = (i,r,s,false)
    rw [rowA_coordinates]
    have hi : (rowA i r s).1.1 = i := by unfold rowA; split_ifs <;> rfl
    rw [hi]
  · change ((rowB i r s).1.1,beltCoordinates ((rowB i r s).1.2 = 1)
      (rowB i r s).2) = (i,r,s,true)
    rw [rowB_coordinates]
    have hi : (rowB i r s).1.1 = i := by unfold rowB; split_ifs <;> rfl
    rw [hi]

@[simp] theorem decode_rowA {k : ℕ} (i : Fin 5) (r s : Fin k) :
    decode (rowA i r s) = (i,r,s,false) := by
  simpa only [rowVertex, Bool.false_eq_true, ite_false] using decode_row i r s false

@[simp] theorem decode_rowB {k : ℕ} (i : Fin 5) (r s : Fin k) :
    decode (rowB i r s) = (i,r,s,true) := by
  simpa only [rowVertex, ite_true] using decode_row i r s true

theorem rowVertex_injective {k : ℕ} :
    Function.Injective (fun x : Fin 5 × Fin k × Fin k × Bool =>
      rowVertex x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  intro x y h
  have hd := congrArg decode h
  simpa using hd

/-- A complete equatorial triangle is reconstructed from its coordinates;
no vertices of either coarse half-panel are omitted. -/
theorem row_decode {k : ℕ} (v : FineVertex k)
    (belt : v.1.2 = 1 ∨ v.1.2 = 2) :
    rowVertex (decode v).1 (decode v).2.1 (decode v).2.2.1 (decode v).2.2.2 = v := by
  rcases v with ⟨⟨i,layer⟩,⟨⟨b,a,c⟩,bound⟩⟩
  rcases belt with hl | hl <;> change layer = _ at hl <;> subst layer
  · cases b
    · have h : a.val+c.val < k := by simpa using bound
      simp [decode,beltCoordinates,rowVertex,rowA,h,Cell.up]
    · have h : a.val+c.val+1 < k := by simpa using bound
      simp [decode,beltCoordinates,rowVertex,rowB,h,Cell.down]
  · cases b
    · have h : a.val+c.val < k := by simpa using bound
      have hn : ¬a.val+c.val+(Cell.reverse a).val+1 < k := by
        simp only [TriangularCellSubdivision.reverse]; omega
      have hv : a.val+c.val+(Cell.reverse a).val+1-k = c.val := by
        simp only [TriangularCellSubdivision.reverse]; omega
      simp [decode,beltCoordinates,rowVertex,rowB,hn,hv,Cell.up]
    · have h : a.val+c.val+1 < k := by simpa using bound
      have hn : ¬a.val+c.val+1+(Cell.reverse a).val < k := by
        simp only [TriangularCellSubdivision.reverse]; omega
      have hv : a.val+c.val+1+(Cell.reverse a).val-k = c.val := by
        simp only [TriangularCellSubdivision.reverse]; omega
      simp [decode,beltCoordinates,rowVertex,rowA,hn,hv,Cell.down]

def dart {k : ℕ} (v : FineVertex k) (side : Fin 3) : FineDart k :=
  (v.1,(v.2,side))

/-- Side meeting A in the same rectangular cell. -/
def pairSide {k : ℕ} (r s : Fin k) : Fin 3 :=
  if r.val+s.val+1 < k then 2 else 0

/-- Side meeting A in the next column. -/
def nextSide {k : ℕ} (r s : Fin k) : Fin 3 :=
  if r.val+s.val+1 < k then 1 else 2

/-- Side leaving the row toward the next row. -/
def outSide {k : ℕ} (r s : Fin k) : Fin 3 :=
  if r.val+s.val+1 < k then 0 else 1

/-- The diagonal of each rectangular cell is an actual fine edge,
including cells straddling the original coarse seam. -/
theorem row_pair {k : ℕ} (i : Fin 5) (r s : Fin k) :
    TriangularRefinement.flip coarse (dart (rowA i r s) 1) =
      dart (rowB i r s) (pairSide r s) := by
  by_cases ha : r.val+s.val < k
  · by_cases hb : r.val+s.val+1 < k
    · have hn : r.val+s.val+1 ≠ k := by omega
      simp [rowA,rowB,ha,hb,hn,dart,pairSide,TriangularRefinement.flip,
        TriangularCellSubdivision.Boundary,TriangularCellSubdivision.flip,
        Cell.up,Cell.down]
    · have he : r.val+s.val+1 = k := by omega
      simp [rowA,rowB,ha,he,dart,pairSide,TriangularRefinement.flip,
        TriangularCellSubdivision.Boundary,TriangularCellSubdivision.segment,
        TriangularCellSubdivision.boundaryDart,coarse,coarseFlip,Cell.up]
  · have hb : ¬r.val+s.val+1 < k := by omega
    have hs : r.val+s.val-k+1 = r.val+s.val+1-k := by omega
    simp [rowA,rowB,ha,hb,dart,pairSide,TriangularRefinement.flip,
      TriangularCellSubdivision.Boundary,TriangularCellSubdivision.flip,
      Cell.up,Cell.down,hs]

/-- Every nonterminal row has its literal successor rung at the same
rectangular column. No occurrence at that successor is assumed. -/
theorem row_rung {k : ℕ} (i : Fin 5) (r s : Fin k) (h : r.val+1 < k) :
    TriangularRefinement.flip coarse (dart (rowB i r s) (outSide r s)) =
      dart (rowA i ⟨r.val+1,h⟩ s) 2 := by
  by_cases hb : r.val+s.val+1 < k
  · have ha : r.val+1+s.val < k := by omega
    simp [rowA,rowB,hb,ha,dart,outSide,TriangularRefinement.flip,
      TriangularCellSubdivision.Boundary,TriangularCellSubdivision.flip,
      Cell.up,Cell.down]
  · have ha : ¬r.val+1+s.val < k := by omega
    have hi : (Cell.reverse s).val+(r.val+s.val+1-k)+1 < k := by
      simp only [TriangularCellSubdivision.reverse]
      omega
    have hn : (Cell.reverse s).val+(r.val+s.val+1-k)+1 ≠ k := by omega
    have he : r.val+1+s.val-k = r.val+s.val+1-k := by omega
    simp [rowA,rowB,hb,ha,hi,hn,he,dart,outSide,TriangularRefinement.flip,
      TriangularCellSubdivision.Boundary,TriangularCellSubdivision.flip,
      Cell.up,Cell.down]

/-- The next column is read through the actual side pairing at the end
of a panel, rather than treating the five panels as independent strips. -/
def nextColumn {k : ℕ} (i : Fin 5) (s : Fin k) : Fin 5 × Fin k :=
  if h : s.val+1 < k then (i,⟨s.val+1,h⟩)
  else (i+1,⟨0,by omega⟩)

/-- The panel wrap is the ordinary successor on all 5k ordered columns. -/
theorem nextColumn_index {k : ℕ} [NeZero k] (i : Fin 5) (s : Fin k) :
    finProdFinEquiv (nextColumn i s) = finProdFinEquiv (i,s)+1 := by
  have hk : 0 < k := NeZero.pos k
  fin_cases i <;> by_cases hs : s.val+1 < k
  all_goals
    apply Fin.ext
    simp [nextColumn,hs,finProdFinEquiv,Fin.add_def,
      show 1 % (5*k) = 1 from Nat.mod_eq_of_lt (by omega)]
  all_goals first
    | rw [Nat.mod_eq_of_lt (by omega)]
    | rw [show s.val+k*4+1 = 5*k by omega,Nat.mod_self]
  all_goals omega

def column {k : ℕ} : Fin (5*k) ≃ Fin 5 × Fin k := finProdFinEquiv.symm

theorem column_next {k : ℕ} [NeZero k] (c : Fin (5*k)) :
    nextColumn (column c).1 (column c).2 = column (c+1) := by
  apply finProdFinEquiv.injective
  rw [nextColumn_index]
  change finProdFinEquiv (finProdFinEquiv.symm c)+1 =
    finProdFinEquiv (finProdFinEquiv.symm (c+1))
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem row_next {k : ℕ} (i : Fin 5) (r s : Fin k) :
    TriangularRefinement.flip coarse (dart (rowB i r s) (nextSide r s)) =
      dart (rowA (nextColumn i s).1 r (nextColumn i s).2) 0 := by
  by_cases hs : s.val+1 < k
  · by_cases hb : r.val+s.val+1 < k
    · have ha : r.val+(s.val+1) < k := by omega
      simp [nextColumn,hs,rowA,rowB,hb,ha,dart,nextSide,TriangularRefinement.flip,
        TriangularCellSubdivision.Boundary,TriangularCellSubdivision.flip,
        Cell.up,Cell.down]
    · have ha : ¬r.val+(s.val+1) < k := by omega
      have hi : 0 < (Cell.reverse s).val := by
        simp only [TriangularCellSubdivision.reverse]; omega
      have hn : (Cell.reverse s).val ≠ 0 := by omega
      have he : r.val+(s.val+1)-k = r.val+s.val+1-k := by omega
      have hr : (Cell.reverse (⟨s.val+1,hs⟩ : Fin k)).val = (Cell.reverse s).val-1 := by
        simp only [TriangularCellSubdivision.reverse]; omega
      simp [nextColumn,hs,rowA,rowB,hb,ha,hi,hn,he,hr,dart,nextSide,
        TriangularRefinement.flip,TriangularCellSubdivision.Boundary,
        TriangularCellSubdivision.flip,Cell.up,Cell.down]
  · have hb : ¬r.val+s.val+1 < k := by omega
    have hr : (Cell.reverse s).val = 0 := by
      simp only [TriangularCellSubdivision.reverse]; omega
    have he : r.val+s.val+1-k = r.val := by omega
    simp [nextColumn,hs,rowA,rowB,hb,hr,he,dart,nextSide,
      TriangularRefinement.flip,TriangularCellSubdivision.Boundary,
      TriangularCellSubdivision.segment,TriangularCellSubdivision.boundaryDart,
      coarse,coarseFlip,Cell.up]

theorem b_rotation_pair {k : ℕ} (r s : Fin k) :
    nextSide r s+1 = pairSide r s := by
  unfold nextSide pairSide
  split_ifs <;> rfl

theorem b_rotation_output {k : ℕ} (r s : Fin k) :
    pairSide r s+1 = outSide r s := by
  unfold pairSide outSide
  split_ifs <;> rfl

theorem b_rotation_next {k : ℕ} (r s : Fin k) :
    outSide r s+1 = nextSide r s := by
  unfold outSide nextSide
  split_ifs <;> rfl

end Mettapedia.GraphTheory.FourColor.RefinedIcosahedralBelt
