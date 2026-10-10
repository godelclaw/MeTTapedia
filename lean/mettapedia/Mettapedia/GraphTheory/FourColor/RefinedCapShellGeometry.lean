import Mettapedia.GraphTheory.FourColor.TriangularRefinementColouring

/-!
# Concentric cycles of an actual refined pentagonal cap

The shell of an elementary triangle is its distance from the central
coarse corner. Each shell has five panels with alternating upright and
inverted triangles. Its cyclic edges and radial edges are read from the
original fine involution. The construction retains the original triangles
and sides; no path, colouring, or later occurrence is assumed.
-/

namespace Mettapedia.GraphTheory.FourColor.RefinedCapShellGeometry

open RefinedIcosahedralBelt TriangularRefinement
namespace Cell
export TriangularCellSubdivision (Triangle up down reverse)
end Cell

abbrev CapVertex (k : ℕ) := Fin 5 × Cell.Triangle k

def level {k : ℕ} (v : CapVertex k) : ℕ :=
  v.2.1.2.1.val+v.2.1.2.2.val+(if v.2.1.1 then 1 else 0)

theorem level_lt {k : ℕ} (v : CapVertex k) : level v < k := v.2.2

/-- The complete ring at radius r, in original panel and cell order. -/
def shellUp {k : ℕ} (r : ℕ) (hr : r < k) (i : Fin 5) (t : ℕ) (ht : t ≤ r) : CapVertex k :=
  (i,Cell.up k (r-t) t (by omega))

def shellDown {k : ℕ} (r : ℕ) (hr : r < k) (i : Fin 5) (t : ℕ) (ht : t < r) : CapVertex k :=
  (i,Cell.down k (r-1-t) t (by omega))

@[simp] theorem level_up {k : ℕ} (r : ℕ) (hr : r < k) (i : Fin 5) (t : ℕ) (ht : t ≤ r) :
    level (shellUp r hr i t ht) = r := by simp [level,shellUp,Cell.up]; omega

@[simp] theorem level_down {k : ℕ} (r : ℕ) (hr : r < k) (i : Fin 5) (t : ℕ) (ht : t < r) :
    level (shellDown r hr i t ht) = r := by simp [level,shellDown,Cell.down]; omega

/-- An upright triangle is its displayed shell vertex. -/
theorem up_coordinates {k : ℕ} (i : Fin 5) (a b : ℕ) (h : a+b < k) :
    shellUp (a+b) h i b (by omega) = (i,Cell.up k a b h) := by
  simp [shellUp]

/-- An inverted triangle is its displayed shell vertex. -/
theorem down_coordinates {k : ℕ} (i : Fin 5) (a b : ℕ) (h : a+b+1 < k) :
    shellDown (a+b+1) h i b (by omega) = (i,Cell.down k a b h) := by
  simp [shellDown]

/-- The original cap is exhausted by the five-panel shells. -/
abbrev ShellPositions (k : ℕ) := (r : Fin k) × (Fin 5 × Fin (2*r.val+1))

def encode {k : ℕ} (v : CapVertex k) : ShellPositions k :=
  ⟨⟨level v,level_lt v⟩,v.1,
    ⟨2*v.2.1.2.2.val+(if v.2.1.1 then 1 else 0),by
      have bound := v.2.2
      simp only [level]
      cases v.2.1.1 <;> dsimp <;> omega⟩⟩

def decode {k : ℕ} (p : ShellPositions k) : CapVertex k :=
  if h : p.2.2.val % 2 = 0 then
    shellUp p.1.val p.1.isLt p.2.1 (p.2.2.val/2) (by have := p.2.2.isLt; omega)
  else
    shellDown p.1.val p.1.isLt p.2.1 (p.2.2.val/2) (by have := p.2.2.isLt; omega)

private theorem panel_heq {m n : ℕ} (same : m = n) (i : Fin 5)
    (a : Fin m) (b : Fin n) (values : a.val = b.val) : HEq (i,a) (i,b) := by
  subst n
  exact heq_of_eq (congrArg (fun a : Fin m => (i,a)) (Fin.ext values))

@[simp] theorem encode_decode {k : ℕ} (p : ShellPositions k) : encode (decode p) = p := by
  rcases p with ⟨⟨r,hr⟩,i,⟨t,ht⟩⟩
  change t < 2*r+1 at ht
  by_cases even : t%2 = 0
  · have sum : r-t/2+t/2 = r := by omega
    have idx : 2*(t/2) = t := by omega
    rw [decode,dite_eq_left even]
    simp [encode,level,shellUp,Cell.up,sum,idx]
    exact panel_heq (by omega) i _ _ (by rfl)
  · have sum : r-1-t/2+t/2+1 = r := by omega
    have idx : 2*(t/2)+1 = t := by omega
    rw [decode,dite_eq_right even]
    simp [encode,level,shellDown,Cell.down,sum,idx]
    exact panel_heq (by omega) i _ _ (by rfl)

@[simp] theorem decode_encode {k : ℕ} (v : CapVertex k) : decode (encode v) = v := by
  rcases v with ⟨i,⟨⟨b,a,c⟩,bound⟩⟩
  cases b
  · have h : a.val+c.val < k := by simpa using bound
    have div : (2*c.val)/2 = c.val := by omega
    have mod : (2*c.val)%2 = 0 := by omega
    simp [decode,encode,level,mod,div,shellUp,Cell.up]
  · have h : a.val+c.val+1 < k := by simpa using bound
    have div : (2*c.val+1)/2 = c.val := by omega
    have mod : (2*c.val+1)%2 ≠ 0 := by omega
    have sub : a.val+c.val+1-1-c.val = a.val := by omega
    simp [decode,encode,level,div,shellDown,Cell.down]

def shellEquiv (k : ℕ) : CapVertex k ≃ ShellPositions k where
  toFun := encode
  invFun := decode
  left_inv := decode_encode
  right_inv := encode_decode

/-- The five odd shell lengths account for every original cap vertex. -/
theorem cap_vertex_card (k : ℕ) : Fintype.card (CapVertex k) = 5*k*k := by
  have shells : ∀ k : ℕ, ∑ r ∈ Finset.range k, 5*(2*r+1) = 5*k*k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,ih]; ring
  rw [Fintype.card_congr (shellEquiv k)]
  simp only [Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  exact (Fin.sum_univ_eq_sum_range (fun r : ℕ => 5*(2*r+1)) k).trans (shells k)

def north {k : ℕ} (v : CapVertex k) : FineVertex k := ((v.1,0),v.2)
def dart {k : ℕ} (v : CapVertex k) (s : Fin 3) : FineDart k := ((north v).1,((north v).2,s))

/-- Consecutive up/down shell vertices share their original cyclic edge. -/
theorem up_to_down {k : ℕ} (r : ℕ) (hr : r < k) (i : Fin 5) (t : ℕ) (ht : t < r) :
    TriangularRefinement.flip coarse (dart (shellUp r hr i t (by omega)) 2) =
      dart (shellDown r hr i t ht) 0 := by
  have positive : 0 < r-t := by omega
  have difference : r-t-1 = r-1-t := by omega
  simp [dart,north,shellUp,shellDown,TriangularRefinement.flip,TriangularCellSubdivision.Boundary,
    TriangularCellSubdivision.flip,Cell.up,Cell.down,positive,show r-t ≠ 0 by omega,difference]

/-- The next upright vertex remains on the same actual shell. -/
theorem down_to_up {k : ℕ} (r : ℕ) (hr : r < k) (i : Fin 5) (t : ℕ) (ht : t < r) :
    TriangularRefinement.flip coarse (dart (shellDown r hr i t ht) 1) =
      dart (shellUp r hr i (t+1) (by omega)) 0 := by
  have difference : r-1-t = r-(t+1) := by omega
  simp [dart,north,shellUp,shellDown,TriangularRefinement.flip,TriangularCellSubdivision.Boundary,
    TriangularCellSubdivision.flip,Cell.up,Cell.down,difference]

/-- The last upright vertex crosses the original seam to the next panel. -/
theorem panel_wrap {k : ℕ} [NeZero k] (r : ℕ) (hr : r < k) (i : Fin 5) :
    TriangularRefinement.flip coarse (dart (shellUp r hr i r (by omega)) 2) =
      dart (shellUp r hr (i+1) 0 (by omega)) 0 := by
  have left : dart (shellUp r hr i r (by omega)) 2 =
      ((i,0),TriangularCellSubdivision.boundaryDart 2 ⟨k-1-r,by omega⟩) := by
    simp [dart,north,shellUp,TriangularCellSubdivision.boundaryDart,
      Cell.up,TriangularCellSubdivision.reverse]
    omega
  rw [left,flip_boundary]
  simp [coarse,coarseFlip,dart,north,shellUp,
    TriangularCellSubdivision.boundaryDart,TriangularCellSubdivision.reverse,Cell.up]
  omega

/-- Every internal outward edge reaches the next shell at the same
original cell coordinates. -/
theorem radial_out {k : ℕ} (r : ℕ) (hr : r+1 < k) (i : Fin 5) (t : ℕ) (ht : t ≤ r) :
    TriangularRefinement.flip coarse (dart (shellUp r (by omega) i t ht) 1) =
      dart (shellDown (r+1) hr i t (by omega)) 2 := by
  have sum : r-t+t = r := by omega
  simp [dart,north,shellUp,shellDown,TriangularRefinement.flip,TriangularCellSubdivision.Boundary,
    TriangularCellSubdivision.flip,Cell.up,Cell.down,sum,show r+1 ≠ k by omega,hr]

/-- The outside ports are precisely the actual ordered coarse-side segments. -/
theorem outer_port {k : ℕ} [NeZero k] (i : Fin 5) (t : Fin k) :
    dart (shellUp (k-1) (by have := NeZero.pos k; omega) i t.val (by omega)) 1 =
      ((i,0),TriangularCellSubdivision.boundaryDart 1 t) := by
  simp [dart,north,shellUp,TriangularCellSubdivision.boundaryDart,
    TriangularCellSubdivision.reverse,Cell.up]

end Mettapedia.GraphTheory.FourColor.RefinedCapShellGeometry
