import MettapediaFourColor.JunctionArmGeometry

/-!
# Completeness of every edge in the extended junction

The explicit constructor is the induced triangular-grid graph on its
coordinates. In particular, no unlisted edge crosses a strip seam or
joins two different arms.
-/
namespace FourColor.JunctionArmGraph
open JunctionFive
variable (lengths : Port → ℕ)

lemma tail_site (p : Port) (x : Fin (lengths p)) (y : Fin 7) :
    site lengths p x.succ y = .inr ⟨p,x,y⟩ := by simp [site]

lemma vertical_edge (p : Port) (x : Fin (lengths p+1)) (y z : Fin 7)
    (next : y.val+1 = z.val) :
    (graph lengths).Adj (site lengths p x y) (site lengths p x z) := by
  let j : Fin 6 := ⟨y.val,by omega⟩
  have a : j.castSucc = y := Fin.ext rfl
  have b : j.succ = z := Fin.ext next
  rw [← a,← b]
  exact Or.inl (Arc.vertical p x j)

lemma horizontal_edge (p : Port) (x z : Fin (lengths p+1)) (y : Fin 7)
    (next : x.val+1 = z.val) :
    (graph lengths).Adj (site lengths p x y) (site lengths p z y) := by
  let j : Fin (lengths p) := ⟨x.val,by omega⟩
  have a : j.castSucc = x := Fin.ext rfl
  have b : j.succ = z := Fin.ext next
  rw [← a,← b]
  exact Or.inl (Arc.horizontal p j y)

lemma diagonal_edge (p : Port) (x z : Fin (lengths p+1)) (y w : Fin 7)
    (right : x.val+1 = z.val) (down : w.val+1 = y.val) :
    (graph lengths).Adj (site lengths p x y) (site lengths p z w) := by
  let a : Fin (lengths p) := ⟨x.val,by omega⟩
  let b : Fin 6 := ⟨w.val,by omega⟩
  have ax : a.castSucc = x := Fin.ext rfl
  have az : a.succ = z := Fin.ext right
  have by' : b.succ = y := Fin.ext down
  have bw : b.castSucc = w := Fin.ext rfl
  rw [← ax,← az,← by',← bw]
  exact Or.inl (Arc.diagonal p a b)

lemma strip_edge (p : Port) (x z : Fin (lengths p+1)) (y w : Fin 7)
    (edge : gridAdjacent (axis p x.val y.val) (axis p z.val w.val)) :
    (graph lengths).Adj (site lengths p x y) (site lengths p z w) := by
  have localEdge : gridAdjacent ((x.val:ℤ),(y.val:ℤ)) ((z.val:ℤ),(w.val:ℤ)) := by
    fin_cases p <;> simp [gridAdjacent,axis,Prod.ext_iff] at edge ⊢ <;> omega
  simp only [gridAdjacent,List.mem_cons,List.not_mem_nil,or_false,Prod.ext_iff,
    Prod.fst_sub,Prod.snd_sub] at localEdge
  rcases localEdge with h | h | h | h | h | h
  · have same : y = w := Fin.ext (by omega)
    subst w
    exact horizontal_edge lengths p x z y (by omega)
  · have same : x = z := Fin.ext (by omega)
    subst z
    exact vertical_edge lengths p x y w (by omega)
  · exact (diagonal_edge lengths p z x w y (by omega) (by omega)).symm
  · have same : y = w := Fin.ext (by omega)
    subst w
    exact (horizontal_edge lengths p z x y (by omega)).symm
  · have same : x = z := Fin.ext (by omega)
    subst z
    exact (vertical_edge lengths p x w y (by omega)).symm
  · exact diagonal_edge lengths p x z y w (by omega) (by omega)

lemma different_arms (p q : Port) (x z : ℕ) (y w : Fin 7)
    (edge : gridAdjacent (axis p (x+1) y.val) (axis q (z+1) w.val)) : p = q := by
  have hy := y.isLt
  have hw := w.isLt
  fin_cases p <;> fin_cases q <;> simp [gridAdjacent,axis,Prod.ext_iff] at edge ⊢ <;> omega

lemma first_column (v : JunctionFive.Vertex) (p : Port) (x : ℕ) (y : Fin 7)
    (edge : gridAdjacent (point v) (axis p (x+1) y.val)) : x = 0 := by
  have bounds := core_bounds v
  fin_cases p <;> simp [gridAdjacent,axis,Prod.ext_iff] at edge <;> omega

theorem seam_neighbours : ∀ (v : JunctionFive.Vertex) (p : Port) (y : Fin 7),
    gridAdjacent (point v) (axis p 1 y.val) ↔
      v = atPort p y ∨ (y.val < 6 ∧ v = atPort p (y+1)) := by
  unfold gridAdjacent
  decide +kernel

lemma core_tail (v : JunctionFive.Vertex) (p : Port) (x : Fin (lengths p)) (y : Fin 7)
    (edge : gridAdjacent (point v) (axis p (x.val+1) y.val)) :
    (graph lengths).Adj (.inl v) (.inr ⟨p,x,y⟩) := by
  have zero := first_column v p x.val y edge
  rw [zero] at edge
  rcases (seam_neighbours v p y).mp edge with same | ⟨small,same⟩
  · subst v
    have h := horizontal_edge lengths p x.castSucc x.succ y rfl
    rw [show site lengths p x.castSucc y = .inl (atPort p y) by simp [site,zero],
      tail_site] at h
    exact h
  · subst v
    have next : y.val+1 = (y+1).val := by
      simp only [Fin.val_add,Fin.val_one]
      exact (Nat.mod_eq_of_lt (by omega : y.val+1 < 7)).symm
    have h := diagonal_edge lengths p x.castSucc x.succ (y+1) y rfl next
    rw [show site lengths p x.castSucc (y+1) = .inl (atPort p (y+1)) by simp [site,zero],
      tail_site] at h
    exact h

/-- The coordinate map loses no adjacency from the actual grid. -/
theorem coordinate_complete {v w : Vertex lengths}
    (edge : gridAdjacent (coordinate lengths v) (coordinate lengths w)) :
    (graph lengths).Adj v w := by
  rcases v with v | ⟨p,x,y⟩ <;> rcases w with w | ⟨q,z,t⟩
  · exact Or.inl (Arc.core v w edge)
  · exact core_tail lengths v q z t edge
  · exact (core_tail lengths w p x y (gridAdjacent_symm edge)).symm
  · have same := different_arms p q x.val z.val y t edge
    subst q
    have h := strip_edge lengths p x.succ z.succ y t edge
    simpa only [tail_site] using h

theorem coordinate_iff (v w : Vertex lengths) :
    (graph lengths).Adj v w ↔ gridAdjacent (coordinate lengths v) (coordinate lengths w) :=
  ⟨edge_coordinate lengths,coordinate_complete lengths⟩

end FourColor.JunctionArmGraph
