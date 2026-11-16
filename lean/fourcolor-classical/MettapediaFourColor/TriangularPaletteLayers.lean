import MettapediaFourColor.PaletteWordRepair

/-!
# Three separated palette layers in literal triangular coordinates

The layers are maxima of two affine coordinates, clipped at three. Each
changes by at most one along every triangular-grid edge. Distinct active
layers have neither a common vertex nor a joining edge. These geometric
facts hold on the whole lattice, independently of junction size or colours.
-/
namespace FourColor.TriangularPaletteLayers

abbrev Point := ℤ × ℤ

def adjacent (p q : Point) : Prop :=
  q-p ∈ ([(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)] : List Point)

def height (i : Fin 3) (p : Point) : ℤ :=
  match i.val with
  | 0 => max (p.1 + 3) (p.1 + p.2 + 3)
  | 1 => max (3-p.2) (3-p.1-p.2)
  | _ => max (3-p.1) (p.2 + 3)

def rank (i : Fin 3) (p : Point) : Fin 4 :=
  ⟨min 3 (height i p).toNat,by omega⟩

theorem lipschitz (i : Fin 3) (p q : Point) (edge : adjacent p q) :
    (rank i p).val ≤ (rank i q).val + 1 ∧ (rank i q).val ≤ (rank i p).val + 1 := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  change (u-x,v-y) ∈ ([(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)] : List Point) at edge
  simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at edge
  rcases edge with h | h | h | h | h | h
  all_goals fin_cases i <;> simp [rank,height] <;> omega

private theorem coordinates_close (p q : Point) (edge : adjacent p q) :
    p.1 ≤ q.1 + 1 ∧ q.1 ≤ p.1 + 1 ∧ p.2 ≤ q.2 + 1 ∧ q.2 ≤ p.2 + 1 ∧
      p.1 + p.2 ≤ q.1 + q.2 + 1 ∧ q.1 + q.2 ≤ p.1 + p.2 + 1 := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  change (u-x,v-y) ∈ ([(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)] : List Point) at edge
  simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at edge
  rcases edge with h | h | h | h | h | h <;> dsimp <;> omega

private theorem incompatible (i j : Fin 3) (different : i ≠ j) (p q : Point)
    (close : p.1 ≤ q.1 + 1 ∧ q.1 ≤ p.1 + 1 ∧ p.2 ≤ q.2 + 1 ∧ q.2 ≤ p.2 + 1 ∧
      p.1 + p.2 ≤ q.1 + q.2 + 1 ∧ q.1 + q.2 ≤ p.1 + p.2 + 1)
    (left : (rank i p).val < 3) (right : (rank j q).val < 3) : False := by
  fin_cases i <;> fin_cases j
  all_goals try exact different rfl
  all_goals simp [rank,height] at left right
  all_goals omega

theorem separate (i j : Fin 3) (different : i ≠ j) (p q : Point)
    (left : (rank i p).val < 3) (right : (rank j q).val < 3) :
    ¬adjacent p q ∧ p ≠ q := by
  constructor
  · intro edge
    exact incompatible i j different p q (coordinates_close p q edge) left right
  · intro same
    subst q
    exact incompatible i j different p p (by omega) left right

end FourColor.TriangularPaletteLayers
