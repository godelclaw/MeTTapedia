import MettapediaFourColor.JunctionArmGraph

/-!
# Literal triangular-grid coordinates for extended junctions

The three arms leave the patch along distinct 120-degree directions.
Every added vertex has a distinct coordinate, and every declared edge is
an actual unit edge of the triangular grid. Lengths are arbitrary.
-/
namespace FourColor.JunctionArmGraph
open JunctionFive

variable (lengths : Port → ℕ)

def gridAdjacent (a b : ℤ × ℤ) : Prop :=
  b-a ∈ ([(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)] : List (ℤ × ℤ))

def axis (p : Port) (x y : ℕ) : ℤ × ℤ :=
  ![((5:ℤ)+x,(y:ℤ)-3),(-2-(x:ℤ)-y,(5:ℤ)+x),((y:ℤ)-3,-2-(x:ℤ)-y)] p

def coordinate : Vertex lengths → ℤ × ℤ
  | .inl v => point v
  | .inr ⟨p,x,y⟩ => axis p (x.val+1) y.val

theorem core_bounds : ∀ v : JunctionFive.Vertex,
    (point v).1 ≤ 5 ∧ (point v).2 ≤ 5 ∧ -5 ≤ (point v).1+(point v).2 := by
  decide +kernel

theorem port_coordinates : ∀ p j, point (atPort p j) = axis p 0 j.val := by
  decide +kernel

lemma axis_outside (p : Port) (x : ℕ) (y : Fin 7) (positive : 0 < x) :
    ¬((axis p x y.val).1 ≤ 5 ∧ (axis p x y.val).2 ≤ 5 ∧
      -5 ≤ (axis p x y.val).1+(axis p x y.val).2) := by
  fin_cases p <;> simp [axis] <;> omega

lemma axis_injective (p q : Port) (x z : ℕ) (y w : Fin 7)
    (same : axis p (x+1) y.val = axis q (z+1) w.val) :
    p = q ∧ x = z ∧ y = w := by
  have hy := y.isLt
  have hw := w.isLt
  have ext : y.val = w.val → y = w := Fin.ext
  fin_cases p <;> fin_cases q <;> simp [axis,Prod.ext_iff] at same ⊢ <;> omega

theorem coordinate_injective : Function.Injective (coordinate lengths) := by
  rintro (v | ⟨p,x,y⟩) (w | ⟨q,z,t⟩) same
  · exact congrArg Sum.inl (point_injective same)
  · have bounds := core_bounds v
    change point v = axis q (z.val+1) t.val at same
    rw [same] at bounds
    exact (axis_outside q (z.val+1) t (by omega) bounds).elim
  · have bounds := core_bounds w
    change axis p (x.val+1) y.val = point w at same
    rw [← same] at bounds
    exact (axis_outside p (x.val+1) y (by omega) bounds).elim
  · obtain ⟨rfl,hx,hy⟩ := axis_injective p q x.val z.val y t same
    have xz : x = z := Fin.ext hx
    subst z
    subst t
    rfl

theorem site_coordinate (p : Port) (x : Fin (lengths p+1)) (y : Fin 7) :
    coordinate lengths (site lengths p x y) = axis p x.val y.val := by
  by_cases zero : x.val = 0
  · simp only [site,zero,dite_true,coordinate]
    exact port_coordinates p y
  · simp only [site,zero,dite_false,coordinate]
    congr 1
    omega

lemma axis_vertical (p : Port) (x y : ℕ) :
    gridAdjacent (axis p x y) (axis p x (y+1)) := by
  fin_cases p <;> simp [gridAdjacent,axis,Prod.ext_iff] <;> omega

lemma axis_horizontal (p : Port) (x y : ℕ) :
    gridAdjacent (axis p x y) (axis p (x+1) y) := by
  fin_cases p <;> simp [gridAdjacent,axis,Prod.ext_iff] <;> omega

lemma axis_diagonal (p : Port) (x y : ℕ) :
    gridAdjacent (axis p x (y+1)) (axis p (x+1) y) := by
  fin_cases p <;> simp [gridAdjacent,axis,Prod.ext_iff] <;> omega

lemma arc_coordinate {v w : Vertex lengths} (edge : Arc lengths v w) :
    gridAdjacent (coordinate lengths v) (coordinate lengths w) := by
  cases edge with
  | core u v edge => exact edge
  | vertical p x y =>
    rw [site_coordinate,site_coordinate]
    exact axis_vertical p x.val y.val
  | horizontal p x y =>
    rw [site_coordinate,site_coordinate]
    exact axis_horizontal p x.val y.val
  | diagonal p x y =>
    rw [site_coordinate,site_coordinate]
    exact axis_diagonal p x.val y.val

lemma gridAdjacent_symm {a b : ℤ × ℤ} (edge : gridAdjacent a b) : gridAdjacent b a := by
  simp [gridAdjacent,Prod.ext_iff] at edge ⊢
  omega

theorem edge_coordinate {v w : Vertex lengths} (edge : (graph lengths).Adj v w) :
    gridAdjacent (coordinate lengths v) (coordinate lengths w) := by
  rcases edge with edge | edge
  · exact arc_coordinate lengths edge
  · exact gridAdjacent_symm (arc_coordinate lengths edge)

end FourColor.JunctionArmGraph
