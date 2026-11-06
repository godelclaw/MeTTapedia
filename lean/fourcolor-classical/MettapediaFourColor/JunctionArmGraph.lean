import MettapediaFourColor.JunctionArms

/-!
# One junction with three independently variable arm lengths

The vertices of each added strip column are retained. Its zero column is
literally the corresponding seven-vertex port of the common junction.
The edge constructors include the shared column, horizontal edges and
all diagonals. A single complete field colours this entire graph.
-/
namespace FourColor.JunctionArmGraph
open TriangularColourFlux JunctionStripPatterns JunctionFive JunctionArms

variable (lengths : Port → ℕ)
abbrev Vertex := JunctionFive.Vertex ⊕ ((p : Port) × Fin (lengths p) × Fin 7)

def site (p : Port) (x : Fin (lengths p+1)) (y : Fin 7) : Vertex lengths :=
  if h : x.val = 0 then .inl (atPort p y)
  else .inr ⟨p,⟨x.val-1,by omega⟩,y⟩

inductive Arc : Vertex lengths → Vertex lengths → Prop
  | core (u v : JunctionFive.Vertex) (edge : JunctionFive.graph.Adj u v) :
      Arc (.inl u) (.inl v)
  | vertical (p : Port) (x : Fin (lengths p+1)) (y : Fin 6) :
      Arc (site lengths p x y.castSucc) (site lengths p x y.succ)
  | horizontal (p : Port) (x : Fin (lengths p)) (y : Fin 7) :
      Arc (site lengths p x.castSucc y) (site lengths p x.succ y)
  | diagonal (p : Port) (x : Fin (lengths p)) (y : Fin 6) :
      Arc (site lengths p x.castSucc y.succ) (site lengths p x.succ y.castSucc)

def value (c : Context) (s : State) : Vertex lengths → Colour
  | .inl v => colouring c s v
  | .inr ⟨p,x,y⟩ => (strip c p (states c s p) (lengths p)).value (x.val+1) y.val

lemma site_value (c : Context) (s : State) (admitted : phase s = portPhase c 0)
    (p : Port) (x : Fin (lengths p+1)) (y : Fin 7) :
    value lengths c s (site lengths p x y) =
      (strip c p (states c s p) (lengths p)).value x.val y.val := by
  by_cases zero : x.val = 0
  · simp only [site,zero,dite_true,value]
    rw [junction_seam c s admitted,at_seam]
  · simp only [site,zero,dite_false,value]
    congr 1
    omega

lemma arc_distinct (c : Context) (s : State) (admitted : phase s = portPhase c 0)
    {v w : Vertex lengths} (edge : Arc lengths v w) :
    value lengths c s v ≠ value lengths c s w := by
  cases edge with
  | core u v edge => exact (colouring c s).valid edge
  | vertical p x y =>
    rw [site_value lengths c s admitted,site_value lengths c s admitted]
    exact (strip c p (states c s p) (lengths p)).vertical x.val (by omega) y.val y.isLt
  | horizontal p x y =>
    rw [site_value lengths c s admitted,site_value lengths c s admitted]
    exact (strip c p (states c s p) (lengths p)).horizontal x.val x.isLt y.val (by omega)
  | diagonal p x y =>
    rw [site_value lengths c s admitted,site_value lengths c s admitted]
    exact (strip c p (states c s p) (lengths p)).diagonal x.val x.isLt y.val y.isLt

def graph : SimpleGraph (Vertex lengths) where
  Adj v w := Arc lengths v w ∨ Arc lengths w v
  symm := ⟨fun _ _ edge => edge.symm⟩
  loopless := ⟨by
    intro v edge
    have admitted : phase 0 = portPhase 0 0 := by decide +kernel
    rcases edge with edge | edge <;> exact arc_distinct lengths 0 0 admitted edge rfl⟩

def colouring (c : Context) (s : State) (admitted : phase s = portPhase c 0) :
    (graph lengths).Coloring Colour := .mk (value lengths c s) (by
  intro v w edge
  rcases edge with edge | edge
  · exact arc_distinct lengths c s admitted edge
  · exact (arc_distinct lengths c s admitted edge).symm)

/-- Each new column contributes seven distinct actual vertices. -/
theorem vertex_count : Fintype.card (Vertex lengths) = 97 + 7*∑ p, lengths p := by
  simp [Vertex,Fintype.card_sigma,Finset.sum_mul,Nat.mul_comm]

end FourColor.JunctionArmGraph
