import Mettapedia.GraphTheory.FourColor.RefinedCapLayerColouring

/-!
# A shared shell colouring of the original refined cap

Each new shell carries both old attachment colours. The exceptional port
positions follow the prescribed segment until that segment reaches a shell's
corner. The construction is recursive in the shell radius, not in a table
of boundary colourings.
-/

namespace Mettapedia.GraphTheory.FourColor.RefinedCapColouring

open RefinedIcosahedralBelt RefinedCapShellGeometry RefinedCapLayerColouring

def colours (t : ℕ) (seed : Color) : ℕ → Color × Color
  | 0 => (seed,red+seed)
  | r+1 =>
    let old := colours t seed r
    if r+1 ≤ t then (red+old.2,old.1) else (old.2,red+old.1)

theorem nonRed_toggle {z : Color} (hz : NonRed z) : NonRed (red+z) := by
  rcases hz with rfl | rfl <;> simp [NonRed]

theorem colours_nonRed (t r : ℕ) (seed : Color) (hseed : NonRed seed) :
    NonRed (colours t seed r).1 ∧ NonRed (colours t seed r).2 := by
  induction r with
  | zero => exact ⟨hseed,nonRed_toggle hseed⟩
  | succ r ih =>
    by_cases h : r+1 ≤ t
    · simpa [colours,h] using And.intro (nonRed_toggle ih.2) ih.1
    · simpa [colours,h] using And.intro ih.2 (nonRed_toggle ih.1)

/-- Changing the seed exchanges both nonred colours together. -/
theorem colours_toggle (t r : ℕ) (seed : Color) :
    colours t (red+seed) r =
      (red+(colours t seed r).1,red+(colours t seed r).2) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [colours,ih]
    split_ifs <;> simp [toggle_twice]

/-- The joint pair is unequal on even-radius shells and equal on odd ones. -/
theorem colours_parity (t r : ℕ) (seed : Color) :
    (colours t seed r).2 =
      if r%2 = 0 then red+(colours t seed r).1 else (colours t seed r).1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    by_cases even : r%2 = 0
    · have odd : (r+1)%2 ≠ 0 := by omega
      have old : (colours t seed r).2 = red+(colours t seed r).1 := by simpa [even] using ih
      by_cases lower : r+1 ≤ t <;> simp [colours,lower,old,odd]
    · have even' : (r+1)%2 = 0 := by omega
      have old : (colours t seed r).2 = (colours t seed r).1 := by simpa [even] using ih
      by_cases lower : r+1 ≤ t <;> simp [colours,lower,old,even']

def cut (t r : ℕ) : ℕ := if r ≤ t then 2*r-1 else 2*t

def startA (t r : ℕ) (seed : Color) : Color :=
  if r ≤ t then (colours t seed (r-1)).2 else red+(colours t seed (r-1)).1

def startB (t r : ℕ) (seed : Color) : Color :=
  if r ≤ t then red+(colours t seed (r-1)).1 else red+(colours t seed (r-1)).2

def cyclic (t r : ℕ) (seed : Color) (q : ℕ) : Color :=
  if r = 0 then
    if q = 0 then red else if q%2 = 0 then red+seed else seed
  else cycle (2*r+1) (cut t r) (startA t r seed) (startB t r seed) q

def outward (t r : ℕ) (seed : Color) (q : ℕ) : Color :=
  if r = 0 then
    if q = 0 then seed else if q = 1 then red+seed else red
  else frame (2*r+1) (cut t r) (startA t r seed) (startB t r seed) q

def ports (t r : ℕ) (seed : Color) (i : Fin 5) (b : ℕ) : Color :=
  if i.val = 0 ∧ b = min t r then (colours t seed r).1
  else if i.val = 1 ∧ b = min t r then (colours t seed r).2 else red

theorem cut_bound (t r : ℕ) (hr : 0 < r) : cut t r < 2*r := by
  unfold cut
  split_ifs <;> omega

theorem starts_nonRed (t r : ℕ) (seed : Color) (hseed : NonRed seed) :
    NonRed (startA t r seed) ∧ NonRed (startB t r seed) := by
  have old := colours_nonRed t (r-1) seed hseed
  unfold startA startB
  split_ifs
  · exact ⟨old.2,nonRed_toggle old.1⟩
  · exact ⟨nonRed_toggle old.1,nonRed_toggle old.2⟩

/-- The two outgoing ports are on adjacent panels at the same segment. -/
theorem outward_up (t r : ℕ) (seed : Color) (i : Fin 5) (b : ℕ) (hb : b ≤ r) :
    outward t r seed (i.val*(2*r+1)+2*b) = ports t r seed i b := by
  cases r with
  | zero =>
    have zero : b = 0 := by omega
    subst b
    fin_cases i <;> simp [outward,ports,colours]
  | succ r =>
    by_cases h : r+1 ≤ t
    · have clamp : min t (r+1) = r+1 := Nat.min_eq_right h
      fin_cases i
      all_goals simp only [outward,cut,startA,startB,ports,colours,
        Nat.add_sub_cancel,Nat.succ_ne_zero,
        ite_false,h,clamp]
      all_goals simp only [frame]
      all_goals split_ifs <;> simp_all only [toggle_twice,true_and,false_and,not_false_eq_true,not_true_eq_false]
      all_goals first | rfl | (exfalso; omega)
    · have clamp : min t (r+1) = t := Nat.min_eq_left (by omega)
      fin_cases i
      all_goals simp only [outward,cut,startA,startB,ports,colours,
        Nat.add_sub_cancel,Nat.succ_ne_zero,
        ite_false,h,clamp]
      all_goals simp only [frame]
      all_goals split_ifs <;> simp_all only [toggle_twice,true_and,false_and,not_false_eq_true,not_true_eq_false]
      all_goals first | rfl | (exfalso; omega)

/-- The two inward ports retain exactly the previous shell's joint choice. -/
theorem outward_down (t r : ℕ) (seed : Color) (i : Fin 5) (b : ℕ) (hb : b ≤ r) :
    outward t (r+1) seed (i.val*(2*(r+1)+1)+2*b+1) = ports t r seed i b := by
  by_cases h : r+1 ≤ t
  · have clamp : min t r = r := Nat.min_eq_right (by omega)
    fin_cases i
    all_goals simp only [outward,cut,startA,startB,ports,
      Nat.add_sub_cancel,Nat.succ_ne_zero,
      ite_false,h,clamp]
    all_goals simp only [frame]
    all_goals split_ifs <;> simp_all only [toggle_twice,true_and,false_and,not_false_eq_true,not_true_eq_false]
    all_goals first | rfl | (exfalso; omega)
  · have clamp : min t r = t := Nat.min_eq_left (by omega)
    fin_cases i
    all_goals simp only [outward,cut,startA,startB,ports,
      Nat.add_sub_cancel,Nat.succ_ne_zero,
      ite_false,h,clamp]
    all_goals simp only [frame]
    all_goals split_ifs <;> simp_all only [toggle_twice,true_and,false_and,not_false_eq_true,not_true_eq_false]
    all_goals first | rfl | (exfalso; omega)

theorem raw_star (t r q : ℕ) (seed : Color) (hseed : NonRed seed)
    (hq : q < 5*(2*r+1)) :
    let left := cyclic t r seed (previous (2*r+1) q)
    let right := cyclic t r seed q
    let out := outward t r seed q
    left ≠ 0 ∧ right ≠ 0 ∧ out ≠ 0 ∧ left ≠ right ∧ left ≠ out ∧ right ≠ out := by
  cases r with
  | zero =>
    rcases hseed with rfl | rfl
    all_goals interval_cases q <;> simp [cyclic,outward,previous]
    all_goals decide
  | succ r =>
    have starts := starts_nonRed t (r+1) seed hseed
    simpa [cyclic,outward] using RefinedCapLayerColouring.star
      (r+1) (cut t (r+1)) (by omega) (cut_bound t (r+1) (by omega))
      (startA t (r+1) seed) (startB t (r+1) seed) starts.1 starts.2 q hq

def index {k : ℕ} (v : CapVertex k) : ℕ :=
  v.1.val*(2*level v+1)+(encode v).2.2.val

theorem index_lt {k : ℕ} (v : CapVertex k) : index v < 5*(2*level v+1) := by
  have bound := (encode v).2.2.isLt
  change (encode v).2.2.val < 2*level v+1 at bound
  have panel := v.1.isLt
  unfold index
  nlinarith

theorem index_up {k : ℕ} (r : ℕ) (hr : r < k) (i : Fin 5) (b : ℕ) (hb : b ≤ r) :
    index (shellUp r hr i b hb) = i.val*(2*r+1)+2*b := by
  unfold index
  rw [level_up]
  rfl

theorem index_down {k : ℕ} (r : ℕ) (hr : r < k) (i : Fin 5) (b : ℕ) (hb : b < r) :
    index (shellDown r hr i b hb) = i.val*(2*r+1)+2*b+1 := by
  unfold index
  rw [level_down]
  change i.val*(2*r+1)+(2*b+1) = i.val*(2*r+1)+2*b+1
  omega

def colourAt (t r : ℕ) (seed : Color) (q : ℕ) (down : Bool) (s : Fin 3) : Color :=
  if down then
    if s = 0 then cyclic t r seed (previous (2*r+1) q)
    else if s = 1 then cyclic t r seed q else outward t r seed q
  else
    if s = 0 then cyclic t r seed (previous (2*r+1) q)
    else if s = 1 then outward t r seed q else cyclic t r seed q

def colour {k : ℕ} (t : ℕ) (seed : Color) (v : CapVertex k) (s : Fin 3) : Color :=
  colourAt t (level v) seed (index v) v.2.1.1 s

theorem colour_nonzero {k : ℕ} (t : ℕ) (seed : Color) (hseed : NonRed seed)
    (v : CapVertex k) (s : Fin 3) : colour t seed v s ≠ 0 := by
  have star := raw_star t (level v) (index v) seed hseed (index_lt v)
  dsimp at star
  cases h : v.2.1.1 <;> fin_cases s <;> simp_all [colour,colourAt]

theorem colour_proper {k : ℕ} (t : ℕ) (seed : Color) (hseed : NonRed seed)
    (v : CapVertex k) : Function.Injective (colour t seed v) := by
  have star := raw_star t (level v) (index v) seed hseed (index_lt v)
  dsimp at star
  intro s u same
  cases h : v.2.1.1 <;> fin_cases s <;> fin_cases u <;> simp_all [colour,colourAt]

theorem colour_up {k : ℕ} (t r : ℕ) (seed : Color) (hr : r < k)
    (i : Fin 5) (b : ℕ) (hb : b ≤ r) (s : Fin 3) :
    colour t seed (shellUp r hr i b hb) s =
      colourAt t r seed (i.val*(2*r+1)+2*b) false s := by
  rw [colour,level_up,index_up]
  rfl

theorem colour_down {k : ℕ} (t r : ℕ) (seed : Color) (hr : r < k)
    (i : Fin 5) (b : ℕ) (hb : b < r) (s : Fin 3) :
    colour t seed (shellDown r hr i b hb) s =
      colourAt t r seed (i.val*(2*r+1)+2*b+1) true s := by
  rw [colour,level_down,index_down]
  rfl

theorem cyclic_up_down {k : ℕ} (t r : ℕ) (seed : Color) (hr : r < k)
    (i : Fin 5) (b : ℕ) (hb : b < r) :
    colour t seed (shellUp r hr i b (by omega)) 2 =
      colour t seed (shellDown r hr i b hb) 0 := by
  rw [colour_up,colour_down]
  change cyclic t r seed (i.val*(2*r+1)+2*b) =
    cyclic t r seed (previous (2*r+1) (i.val*(2*r+1)+2*b+1))
  have prev : previous (2*r+1) (i.val*(2*r+1)+2*b+1) = i.val*(2*r+1)+2*b := by
    simp [previous]
  rw [prev]

theorem cyclic_down_up {k : ℕ} (t r : ℕ) (seed : Color) (hr : r < k)
    (i : Fin 5) (b : ℕ) (hb : b < r) :
    colour t seed (shellDown r hr i b hb) 1 =
      colour t seed (shellUp r hr i (b+1) (by omega)) 0 := by
  rw [colour_down,colour_up]
  change cyclic t r seed (i.val*(2*r+1)+2*b+1) =
    cyclic t r seed (previous (2*r+1) (i.val*(2*r+1)+2*(b+1)))
  have prev : previous (2*r+1) (i.val*(2*r+1)+2*(b+1)) = i.val*(2*r+1)+2*b+1 := by
    unfold previous
    rw [ite_eq_right (by omega)]
    omega
  rw [prev]

theorem cyclic_panel_wrap {k : ℕ} (t r : ℕ) (seed : Color) (hr : r < k) (i : Fin 5) :
    colour t seed (shellUp r hr i r (by omega)) 2 =
      colour t seed (shellUp r hr (i+1) 0 (by omega)) 0 := by
  rw [colour_up,colour_up]
  change cyclic t r seed (i.val*(2*r+1)+2*r) =
    cyclic t r seed (previous (2*r+1) ((i+1).val*(2*r+1)))
  have prev : previous (2*r+1) ((i+1).val*(2*r+1)) = i.val*(2*r+1)+2*r := by
    fin_cases i <;> simp [previous] <;> omega
  rw [prev]

theorem radial_join {k : ℕ} (t r : ℕ) (seed : Color) (hr : r+1 < k)
    (i : Fin 5) (b : ℕ) (hb : b ≤ r) :
    colour t seed (shellUp (k := k) r (by omega) i b hb) 1 =
      colour t seed (shellDown (r+1) hr i b (by omega)) 2 := by
  rw [colour_up,colour_down]
  change outward t r seed (i.val*(2*r+1)+2*b) =
    outward t (r+1) seed (i.val*(2*(r+1)+1)+2*b+1)
  rw [outward_up t r seed i b hb,outward_down t r seed i b hb]

/-- All original boundary segments have an explicit common two-port word. -/
theorem boundary_readback {k : ℕ} (t : Fin k) (seed : Color) (i : Fin 5) (b : Fin k) :
    colour t.val seed (shellUp (k := k) (k-1) (by have := t.isLt; omega) i b.val (by omega)) 1 =
      if i.val = 0 ∧ b = t then (colours t.val seed (k-1)).1
      else if i.val = 1 ∧ b = t then (colours t.val seed (k-1)).2 else red := by
  rw [colour_up]
  change outward t (k-1) seed (i.val*(2*(k-1)+1)+2*b.val) = _
  rw [outward_up t (k-1) seed i b.val (by have := b.isLt; omega)]
  simp only [ports,Nat.min_eq_left (show t.val ≤ k-1 by omega)]
  have equal : b.val = t.val ↔ b = t := Fin.ext_iff.symm
  simp only [equal]

/-- Read the cap assignment at an actual original fine dart. -/
def fineColour {k : ℕ} (t : ℕ) (seed : Color) (d : FineDart k) : Color :=
  colour t seed (d.1.1,d.2.1) d.2.2

@[simp] theorem fineColour_dart {k : ℕ} (t : ℕ) (seed : Color)
    (v : CapVertex k) (s : Fin 3) : fineColour t seed (dart v s) = colour t seed v s := rfl

private theorem mate_forward {k : ℕ} (t : ℕ) (seed : Color)
    (u v : CapVertex k) (s z : Fin 3)
    (edge : TriangularRefinement.flip coarse (dart u s) = dart v z)
    (same : colour t seed u s = colour t seed v z) :
    fineColour t seed (TriangularRefinement.flip coarse (dart u s)) = colour t seed u s := by
  rw [edge,fineColour_dart,same]

private theorem mate_reverse {k : ℕ} (t : ℕ) (seed : Color)
    (u v : CapVertex k) (s z : Fin 3)
    (edge : TriangularRefinement.flip coarse (dart u s) = dart v z)
    (same : colour t seed u s = colour t seed v z) :
    fineColour t seed (TriangularRefinement.flip coarse (dart v z)) = colour t seed v z := by
  have back : TriangularRefinement.flip coarse (dart v z) = dart u s := by
    rw [←edge,TriangularRefinement.flip_involutive]
  rw [back,fineColour_dart,same]

private theorem up_slot_eq {k : ℕ} (r : ℕ) (hr : r < k) (i : Fin 5)
    (b c : ℕ) (hb : b ≤ r) (hc : c ≤ r) (same : b = c) :
    shellUp r hr i b hb = shellUp r hr i c hc := by
  subst c
  rfl

private theorem down_radius_eq {k : ℕ} (r u : ℕ) (hr : r < k) (hu : u < k)
    (i : Fin 5) (b : ℕ) (hb : b < r) (hc : b < u) (same : r = u) :
    shellDown r hr i b hb = shellDown u hu i b hc := by
  subst u
  rfl

/-- Exhaust every original mate of an upright cap triangle, except its
external port when it lies on the last shell. -/
theorem internal_up {k : ℕ} [NeZero k] (t : ℕ) (seed : Color)
    (r : ℕ) (hr : r < k) (i : Fin 5) (b : ℕ) (hb : b ≤ r)
    (s : Fin 3) (inside : s ≠ 1 ∨ r+1 < k) :
    fineColour t seed (TriangularRefinement.flip coarse (dart (shellUp r hr i b hb) s)) =
      colour t seed (shellUp r hr i b hb) s := by
  fin_cases s
  · by_cases zero : b = 0
    · subst b
      simpa using mate_reverse (k := k) t seed _ _ _ _
        (panel_wrap r hr (i-1)) (cyclic_panel_wrap t r seed hr (i-1))
    · have positive : 0 < b := by omega
      have last : b-1+1 = b := by omega
      have result := mate_reverse (k := k) t seed _ _ _ _
        (down_to_up r hr i (b-1) (by omega))
        (cyclic_down_up t r seed hr i (b-1) (by omega))
      rw [up_slot_eq r hr i (b-1+1) b (by omega) hb last] at result
      exact result
  · have next : r+1 < k := by
      rcases inside with impossible | next
      · exact False.elim (impossible rfl)
      · exact next
    exact mate_forward (k := k) t seed _ _ _ _ (radial_out r next i b hb)
      (radial_join t r seed next i b hb)
  · by_cases inner : b < r
    · exact mate_forward (k := k) t seed _ _ _ _ (up_to_down r hr i b inner)
        (cyclic_up_down t r seed hr i b inner)
    · have last : b = r := by omega
      subst b
      exact mate_forward (k := k) t seed _ _ _ _ (panel_wrap r hr i)
        (cyclic_panel_wrap t r seed hr i)

/-- Every original mate of an inverted cap triangle remains inside the cap. -/
theorem internal_down {k : ℕ} (t : ℕ) (seed : Color)
    (r : ℕ) (hr : r < k) (i : Fin 5) (b : ℕ) (hb : b < r) (s : Fin 3) :
    fineColour t seed (TriangularRefinement.flip coarse (dart (shellDown r hr i b hb) s)) =
      colour t seed (shellDown r hr i b hb) s := by
  fin_cases s
  · exact mate_reverse (k := k) t seed _ _ _ _ (up_to_down r hr i b hb)
      (cyclic_up_down t r seed hr i b hb)
  · exact mate_forward (k := k) t seed _ _ _ _ (down_to_up r hr i b hb)
      (cyclic_down_up t r seed hr i b hb)
  · have positive : 0 < r := by omega
    have next : r-1+1 = r := by omega
    have result := mate_reverse (k := k) t seed _ _ _ _
      (radial_out (r-1) (by omega) i b (by omega))
      (radial_join t (r-1) seed (by omega) i b (by omega))
    rw [down_radius_eq (r-1+1) r (by omega) hr i b (by omega) hb next] at result
    exact result

/-- The sole external side is the upright triangle's side 1 at the outer shell. -/
def IsPort {k : ℕ} (v : CapVertex k) (s : Fin 3) : Prop :=
  v.2.1.1 = false ∧ s = 1 ∧ level v+1 = k

/-- All cap edges have their literal original mate and the same colour.
The only excluded edges are the displayed ports to the belt. -/
theorem internal_mate {k : ℕ} [NeZero k] (t : ℕ) (seed : Color)
    (v : CapVertex k) (s : Fin 3) (inside : ¬ IsPort v s) :
    fineColour t seed (TriangularRefinement.flip coarse (dart v s)) = colour t seed v s := by
  rcases v with ⟨i,⟨⟨down,a,b⟩,bound⟩⟩
  cases down
  · have h : a.val+b.val < k := by simpa using bound
    change ¬ IsPort (i,Cell.up k a.val b.val h) s at inside
    change fineColour t seed (TriangularRefinement.flip coarse
      (dart (i,Cell.up k a.val b.val h) s)) = colour t seed (i,Cell.up k a.val b.val h) s
    rw [←up_coordinates i a.val b.val h] at inside ⊢
    apply internal_up t seed _ h i b.val (by omega) s
    by_cases side : s = 1
    · right
      have no : a.val+b.val+1 ≠ k := by
        intro last
        apply inside
        simp [IsPort,shellUp,Cell.up,level,side,last]
      omega
    · exact Or.inl side
  · have h : a.val+b.val+1 < k := by simpa using bound
    change fineColour t seed (TriangularRefinement.flip coarse
      (dart (i,Cell.down k a.val b.val h) s)) = colour t seed (i,Cell.down k a.val b.val h) s
    rw [←down_coordinates i a.val b.val h]
    exact internal_down t seed _ h i b.val (by omega) s

/-- Read the same ordered word on the original coarse-side darts. -/
theorem original_boundary {k : ℕ} [NeZero k] (t : Fin k) (seed : Color)
    (i : Fin 5) (b : Fin k) :
    fineColour t.val seed ((i,0),TriangularCellSubdivision.boundaryDart 1 b) =
      if i.val = 0 ∧ b = t then (colours t.val seed (k-1)).1
      else if i.val = 1 ∧ b = t then (colours t.val seed (k-1)).2 else red := by
  rw [←outer_port i b,fineColour_dart]
  exact boundary_readback t seed i b

end Mettapedia.GraphTheory.FourColor.RefinedCapColouring
