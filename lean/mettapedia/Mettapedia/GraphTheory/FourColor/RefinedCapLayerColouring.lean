import Mettapedia.GraphTheory.FourColor.RefinedCapShellGeometry

/-!
# Colouring a five-panel odd shell through two shared cuts

The two alternating arcs retain both old attachment colours. Four radial
ports carry the resulting joint boundary; every other radial edge is red.
These formulas are uniform in the panel length and cut position.
-/

namespace Mettapedia.GraphTheory.FourColor.RefinedCapLayerColouring

def NonRed (z : Color) : Prop := z = blue ∨ z = purple

def altern (n : ℕ) (z : Color) : Color := if n % 2 = 0 then z else red+z

def cycle (L c : ℕ) (a b : Color) (q : ℕ) : Color :=
  if q = c ∨ q = c+L then red
  else if c < q ∧ q < c+L then altern (q-c-1) a
  else if c+L < q then altern (q-c-L-1) b
  else altern (q+5*L-c-L-1) b

def previous (L q : ℕ) : ℕ := if q = 0 then 5*L-1 else q-1

def radial (L c : ℕ) (a b : Color) (q : ℕ) : Color :=
  cycle L c a b (previous L q) + cycle L c a b q

def frame (L c : ℕ) (a b : Color) (q : ℕ) : Color :=
  if q = c then red+b
  else if q = c+1 then red+a
  else if q = c+L then a
  else if q = c+L+1 then red+b
  else red

@[simp] theorem toggle_twice (z : Color) : red+(red+z) = z := by
  rw [←add_assoc,color_add_self,zero_add]

@[simp] theorem altern_zero (z : Color) : altern 0 z = z := rfl

theorem altern_even (n : ℕ) (hn : n%2 = 0) (z : Color) : altern n z = z := by
  simp [altern,hn]

theorem altern_odd (n : ℕ) (hn : n%2 = 1) (z : Color) : altern n z = red+z := by
  simp [altern,hn]

theorem altern_succ (n : ℕ) (z : Color) : altern (n+1) z = red+altern n z := by
  by_cases even : n%2 = 0
  · have odd : (n+1)%2 = 1 := by omega
    simp [altern,even,odd]
  · have odd : n%2 = 1 := by omega
    have even' : (n+1)%2 = 0 := by omega
    simp [altern,odd,even']

theorem altern_pair (n : ℕ) (z : Color) : altern n z + altern (n+1) z = red := by
  rw [altern_succ,add_left_comm,color_add_self,add_zero]

theorem cycle_first_cut (L c : ℕ) (a b : Color) : cycle L c a b c = red := by
  simp [cycle]

theorem cycle_second_cut (L c : ℕ) (a b : Color) : cycle L c a b (c+L) = red := by
  simp [cycle]

theorem cycle_short (L c q : ℕ) (a b : Color) (lo : c < q) (hi : q < c+L) :
    cycle L c a b q = altern (q-c-1) a := by
  simp [cycle,show q ≠ c by omega,show q ≠ c+L by omega,lo,hi]

theorem cycle_after (L c q : ℕ) (a b : Color) (hL : 0 < L) (lo : c+L < q) :
    cycle L c a b q = altern (q-c-L-1) b := by
  simp [cycle,show q ≠ c by omega,show q ≠ c+L by omega,show ¬q < c+L by omega,lo]

theorem cycle_before (L c q : ℕ) (a b : Color) (hL : 0 < L) (hi : q < c) :
    cycle L c a b q = altern (q+5*L-c-L-1) b := by
  simp [cycle,show q ≠ c by omega,show q ≠ c+L by omega,
    show ¬c < q by omega,show ¬c+L < q by omega]

/-- The two arc interiors give red radial edges; their four ends retain
both attachment colours. No colour choices are discarded. -/
theorem radial_readback (r c : ℕ) (hr : 0 < r) (hc : c < 2*r)
    (a b : Color) (q : ℕ) (hq : q < 5*(2*r+1)) :
    radial (2*r+1) c a b q = frame (2*r+1) c a b q := by
  have hL : 0 < 2*r+1 := by omega
  by_cases h0 : q = c
  · subst q
    have frame_eq : frame (2*r+1) c a b c = red+b := by simp [frame]
    rw [frame_eq,radial,cycle_first_cut]
    by_cases zero : c = 0
    · subst c
      rw [previous,ite_eq_left rfl,cycle_after _ _ _ _ _ hL (by omega)]
      rw [altern_even _ (by omega)]
      exact add_comm b red
    · rw [previous,ite_eq_right zero,cycle_before _ _ _ _ _ hL (by omega)]
      rw [altern_even _ (by omega)]
      exact add_comm b red
  by_cases h1 : q = c+1
  · subst q
    have prev : previous (2*r+1) (c+1) = c := by simp [previous]
    have frame_eq : frame (2*r+1) c a b (c+1) = red+a := by simp [frame]
    rw [frame_eq,radial,prev,cycle_first_cut,cycle_short _ _ _ _ _ (by omega) (by omega)]
    simp
  by_cases h2 : q = c+(2*r+1)
  · subst q
    have prev : previous (2*r+1) (c+(2*r+1)) = c+(2*r+1)-1 := by
      simp [previous]
    have frame_eq : frame (2*r+1) c a b (c+(2*r+1)) = a := by
      simp [frame,hr.ne']
    rw [frame_eq,radial,prev,cycle_second_cut,
      cycle_short _ _ _ _ _ (by omega) (by omega),altern_odd _ (by omega)]
    rw [add_right_comm,color_add_self,zero_add]
  by_cases h3 : q = c+(2*r+1)+1
  · subst q
    have prev : previous (2*r+1) (c+(2*r+1)+1) = c+(2*r+1) := by simp [previous]
    have frame_eq : frame (2*r+1) c a b (c+(2*r+1)+1) = red+b := by
      simp [frame,show c+(2*r+1)+1 ≠ c by omega]
    rw [frame_eq,radial,prev,cycle_second_cut,cycle_after _ _ _ _ _ hL (by omega)]
    rw [show c+(2*r+1)+1-c-(2*r+1)-1 = 0 by omega,altern_zero]
  rw [frame,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,radial]
  by_cases before : q < c
  · rw [cycle_before _ _ _ _ _ hL before]
    by_cases zero : q = 0
    · subst q
      rw [previous,ite_eq_left rfl,cycle_after _ _ _ _ _ hL (by omega)]
      have adjacent : 0+5*(2*r+1)-c-(2*r+1)-1 =
          (5*(2*r+1)-1-c-(2*r+1)-1)+1 := by omega
      rw [adjacent,altern_pair]
    · rw [previous,ite_eq_right zero,cycle_before _ _ _ _ _ hL (by omega)]
      have adjacent : q+5*(2*r+1)-c-(2*r+1)-1 =
          (q-1+5*(2*r+1)-c-(2*r+1)-1)+1 := by omega
      rw [adjacent,altern_pair]
  · by_cases middle : q < c+(2*r+1)
    · rw [cycle_short _ _ _ _ _ (by omega) middle]
      rw [previous,ite_eq_right (by omega),cycle_short _ _ _ _ _ (by omega) (by omega)]
      have adjacent : q-c-1 = (q-1-c-1)+1 := by omega
      rw [adjacent,altern_pair]
    · rw [cycle_after (2*r+1) c q a b hL (by omega)]
      rw [previous,ite_eq_right (by omega),cycle_after _ _ _ _ _ hL (by omega)]
      have adjacent : q-c-(2*r+1)-1 = (q-1-c-(2*r+1)-1)+1 := by omega
      rw [adjacent,altern_pair]

theorem cycle_nonzero (L c q : ℕ) (a b : Color) (ha : NonRed a) (hb : NonRed b) :
    cycle L c a b q ≠ 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  all_goals simp only [cycle,altern]
  all_goals split_ifs <;> decide

theorem frame_nonzero (L c q : ℕ) (a b : Color) (ha : NonRed a) (hb : NonRed b) :
    frame L c a b q ≠ 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  all_goals simp only [frame]
  all_goals split_ifs <;> decide

/-- All three incident colours are distinct and nonzero. -/
theorem star (r c : ℕ) (hr : 0 < r) (hc : c < 2*r)
    (a b : Color) (ha : NonRed a) (hb : NonRed b)
    (q : ℕ) (hq : q < 5*(2*r+1)) :
    let left := cycle (2*r+1) c a b (previous (2*r+1) q)
    let right := cycle (2*r+1) c a b q
    let out := frame (2*r+1) c a b q
    left ≠ 0 ∧ right ≠ 0 ∧ out ≠ 0 ∧ left ≠ right ∧ left ≠ out ∧ right ≠ out := by
  dsimp
  have left := cycle_nonzero (2*r+1) c (previous (2*r+1) q) a b ha hb
  have right := cycle_nonzero (2*r+1) c q a b ha hb
  have out := frame_nonzero (2*r+1) c q a b ha hb
  have equation := radial_readback r c hr hc a b q hq
  change cycle (2*r+1) c a b (previous (2*r+1) q) +
    cycle (2*r+1) c a b q = _ at equation
  refine ⟨left,right,out,?_,?_,?_⟩
  · intro same
    rw [same,color_add_self] at equation
    exact out equation.symm
  · rw [←equation]
    exact (add_ne_left_of_ne_zero right).symm
  · rw [←equation]
    exact (add_ne_right_of_ne_zero left).symm

end Mettapedia.GraphTheory.FourColor.RefinedCapLayerColouring
