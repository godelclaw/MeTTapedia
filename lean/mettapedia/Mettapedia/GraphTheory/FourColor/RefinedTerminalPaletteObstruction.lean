import Mettapedia.GraphTheory.FourColor.TriangularRefinementColouring
import Mettapedia.GraphTheory.FourColor.ZigzagRingDynamics
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# A terminal row cannot simply reuse coarse cap palettes

The statement concerns actual joint colouring support of a zigzag row.
Each cap supplies five constant blocks, one for each coarse side. Moving
one block origin inside another forces the five incoming colours to be
equal. Nonconstant coarse cap palettes therefore need repair before they
can serve as a one-row terminal. This is an obstruction to that palette
policy, not to colourability of the terminal maps.
-/

namespace Mettapedia.GraphTheory.FourColor.RefinedTerminalPaletteObstruction

open GoertzelV24OpenTangleComposition ZigzagRing
open Fin.NatCast

/-- A physical row cannot change colour within a constant input run. -/
theorem plateau {w : ℕ} [NeZero w] {x y : Fin w → Color}
    (h : (ring w).AcceptsBoundaryWords x y) (i : Fin w)
    (same : x (i+1) = x i) : y i = x i := by
  obtain ⟨a,ha,rfl⟩ := (accepts_iff w x y).mp h
  have avoid : a i ≠ x (i+1) := by rw [same]; exact ha.a_ne_x i
  exact ((ha.cursor w i).1 avoid).2.trans same

variable (k : ℕ) [NeZero k]

def portIndex (i : Fin 5) (s : ℕ) (hs : s < k) : Fin (5*k) :=
  finProdFinEquiv (i,⟨s,hs⟩)

def blocks (x : Fin 5 → Color) (c : Fin (5*k)) : Color :=
  x (finProdFinEquiv.symm c).1

def moved (x : Fin 5 → Color) (p : ℕ) (c : Fin (5*k)) : Color :=
  blocks k x (c+(p : Fin (5*k)))

omit [NeZero k] in
@[simp] theorem blocks_at (x : Fin 5 → Color) (i : Fin 5) (s : ℕ) (hs : s < k) :
    blocks k x (portIndex k i s hs) = x i := by
  simp [blocks,portIndex]

theorem at_add (i : Fin 5) (s p : ℕ) (hs : s < k) (hsp : s+p < k) :
    portIndex k i s hs + (p : Fin (5*k)) = portIndex k i (s+p) hsp := by
  have hk : 0 < k := NeZero.pos k
  apply Fin.ext
  simp [portIndex,finProdFinEquiv,Fin.add_def,
    Nat.mod_eq_of_lt (show p < 5*k by omega)]
  have hi : i.val ≤ 4 := by have := i.isLt; omega
  have bound := Nat.mul_le_mul_left k hi
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem at_wrap (i : Fin 5) (p : ℕ) (hp : 0 < p) (hpk : p < k) :
    portIndex k i (k-p) (by omega) + (p : Fin (5*k)) = portIndex k (i+1) 0 (by omega) := by
  have hk : 0 < k := NeZero.pos k
  fin_cases i <;> apply Fin.ext <;>
    simp [portIndex,finProdFinEquiv,Fin.add_def,
      Nat.mod_eq_of_lt (show p < 5*k by omega)]
  all_goals first
    | (rw [Nat.mod_eq_of_lt (by omega)]; omega)
    | rw [show k-p+k*4+p = 5*k by omega,Nat.mod_self]

/-- Interior phase changes cannot join two nonconstant five-block words
through a single actual row, regardless of the chosen second cap palette. -/
theorem constant_of_one_row (p : ℕ) (hp : 0 < p) (hpk : p+1 < k)
    (x y : Fin 5 → Color)
    (h : (ring (5*k)).AcceptsBoundaryWords (moved k x p) (blocks k y)) :
    ∀ i, x i = x 0 := by
  have hk : 0 < k := NeZero.pos k
  have first : ∀ i, y i = x i := by
    intro i
    have h0 := plateau h (portIndex k i 0 hk) ?_
    · simpa only [moved,at_add k i 0 p hk (by omega),zero_add,blocks_at] using h0
    · change blocks k x ((portIndex k i 0 hk+1)+(p : Fin (5*k))) =
        blocks k x (portIndex k i 0 hk+(p : Fin (5*k)))
      have left : (portIndex k i 0 hk+1)+(p : Fin (5*k)) =
          portIndex k i (p+1) hpk := by
        rw [add_right_comm,at_add k i 0 p hk (by omega)]
        simpa only [zero_add,Nat.cast_one] using at_add k i p 1 (by omega) hpk
      rw [left,at_add k i 0 p hk (by omega)]
      simp
  have next : ∀ i, y i = x (i+1) := by
    intro i
    have h0 := plateau h (portIndex k i (k-p) (by omega)) ?_
    · simpa only [blocks_at,moved,at_wrap k i p hp (by omega)] using h0
    · change blocks k x ((portIndex k i (k-p) (by omega)+1)+(p : Fin (5*k))) =
        blocks k x (portIndex k i (k-p) (by omega)+(p : Fin (5*k)))
      have step := at_add k (i+1) 0 1 hk (by omega)
      simp only [zero_add,Nat.cast_one] at step
      rw [add_right_comm,at_wrap k i p hp (by omega),step]
      simp
  have equal : ∀ i : Fin 5, x (i+1) = x i := fun i => (next i).symm.trans (first i)
  have h0 := equal 0
  have h1 := equal 1
  have h2 := equal 2
  have h3 := equal 3
  intro i
  fin_cases i <;> simp_all

theorem no_one_row (p : ℕ) (hp : 0 < p) (hpk : p+1 < k)
    (x y : Fin 5 → Color) (nonconstant : ∃ i, x i ≠ x 0) :
    ¬ (ring (5*k)).AcceptsBoundaryWords (moved k x p) (blocks k y) := by
  intro h
  obtain ⟨i,hi⟩ := nonconstant
  exact hi (constant_of_one_row k p hp hpk x y h i)

open RefinedIcosahedralBelt TriangularRefinementColouring

def northWord (P : Palette coarse) (i : Fin 5) : Color := P.colour ((i,0),1)

/-- A coarse pentagonal cap cannot have one colour on all five ports.
Summing its five vertex equations counts each internal edge twice. -/
theorem north_nonconstant (P : Palette coarse) :
    ∃ i, northWord P i ≠ northWord P 0 := by
  by_contra missing
  have same : ∀ i, northWord P i = northWord P 0 := by
    intro i
    by_contra different
    exact missing ⟨i,different⟩
  let edge : Fin 5 → Color := fun i => P.colour ((i,0),2)
  have equation : ∀ i, northWord P i = edge (i-1)+edge i := by
    intro i
    have back := P.mate ((i,0),0)
    change P.colour ((i-1,0),2) = P.colour ((i,0),0) at back
    change P.colour ((i,0),1) = P.colour ((i-1,0),2)+P.colour ((i,0),2)
    rw [back]
    exact third_eq_add (P.nonzero _) (P.nonzero _) (P.nonzero _)
      ((P.proper (i,0)).ne (by decide : (0 : Fin 3) ≠ 2))
      ((P.proper (i,0)).ne (by decide : (0 : Fin 3) ≠ 1))
      ((P.proper (i,0)).ne (by decide : (2 : Fin 3) ≠ 1))
  have h0 : northWord P 0 = edge 4+edge 0 := by
    simpa only [zero_sub,show -(1 : Fin 5) = 4 from by decide] using equation 0
  have h1 : northWord P 1 = edge 0+edge 1 := by simpa using equation 1
  have h2 : northWord P 2 = edge 1+edge 2 := by simpa using equation 2
  have h3 : northWord P 3 = edge 2+edge 3 := by simpa using equation 3
  have h4 : northWord P 4 = edge 3+edge 4 := by simpa using equation 4
  have zero : northWord P 0+northWord P 1+northWord P 2+northWord P 3+northWord P 4 = 0 := by
    rw [h0,h1,h2,h3,h4]
    calc
      _ = (edge 0+edge 0)+(edge 1+edge 1)+(edge 2+edge 2)+
          (edge 3+edge 3)+(edge 4+edge 4) := by abel
      _ = 0 := by simp
  have contradiction : northWord P 0 = 0 := by
    simpa only [same 1,same 2,same 3,same 4,color_add_self,zero_add] using zero
  exact P.nonzero ((0,0),1) contradiction

/-- Choosing a different coarse colouring does not repair this policy. -/
theorem every_coarse_north_no_one_row (P : Palette coarse)
    (p : ℕ) (hp : 0 < p) (hpk : p+1 < k) (y : Fin 5 → Color) :
    ¬ (ring (5*k)).AcceptsBoundaryWords (moved k (northWord P) p) (blocks k y) :=
  no_one_row k p hp hpk (northWord P) y (north_nonconstant P)

/-- Original fine cap ports, in the displayed panel/segment order. -/
def northDart (c : Fin (5*k)) : FineDart k :=
  (((finProdFinEquiv.symm c).1,0),
    TriangularRefinement.Cell.boundaryDart 1 (finProdFinEquiv.symm c).2)

/-- The five blocks are read from actual native-coloured cap edges. -/
theorem source_north_word (P : Palette coarse) (c : Fin (5*k)) :
    edgeColouring coarse P ((RefinedIcosahedralBelt.map k).edgeOf (northDart k c)) =
      blocks k (northWord P) c :=
  boundary_readback coarse P _ 1 _

/-- The obstruction consumes the original cap's edge-colour observations;
identification of a sewn terminal map with this port order is separate. -/
theorem source_north_no_one_row (P : Palette coarse)
    (p : ℕ) (hp : 0 < p) (hpk : p+1 < k) (y : Fin 5 → Color) :
    ¬ (ring (5*k)).AcceptsBoundaryWords
      (fun c => edgeColouring coarse P ((RefinedIcosahedralBelt.map k).edgeOf
        (northDart k (c+(p : Fin (5*k)))))) (blocks k y) := by
  intro h
  apply every_coarse_north_no_one_row k P p hp hpk y
  change (ring (5*k)).AcceptsBoundaryWords
    (fun c => blocks k (northWord P) (c+(p : Fin (5*k)))) (blocks k y)
  simpa only [source_north_word] using h

/-- The phase left after maximal odd-height shortening satisfies the
obstruction's domain at every nontrivial odd refinement. -/
theorem odd_terminal_policy (P : Palette coarse) (r : ℕ) (hr : 0 < r)
    (odd : k = 2*r+1) (y : Fin 5 → Color) :
    ¬ (ring (5*k)).AcceptsBoundaryWords (moved k (northWord P) r) (blocks k y) :=
  every_coarse_north_no_one_row k P r hr (by omega) y

/-- The native lifted north-cap colouring is one concrete consumer. -/
theorem native_north_no_one_row (p : ℕ) (hp : 0 < p) (hpk : p+1 < k)
    (y : Fin 5 → Color) :
    ¬ (ring (5*k)).AcceptsBoundaryWords
      (moved k (fun i => TriangularRefinementColouring.Icosahedral.palette.colour ((i,0),1)) p)
      (blocks k y) := by
  exact every_coarse_north_no_one_row k Icosahedral.palette p hp hpk y

end Mettapedia.GraphTheory.FourColor.RefinedTerminalPaletteObstruction
