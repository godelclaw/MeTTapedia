import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Int.Interval
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin

/-!
# Visits to a site in a centered four-dimensional block

A connector visits the coordinates in order of increasing rank, finishing
each before starting another. A signed cyclic shift acts freely on nonzero
sites, preserves the sum norm and acts on both displacements and orders.
Each connector meets at most one point of an orbit. This gives a uniform
visit count for all odd sides without an enumeration of translated paths.
-/

set_option autoImplicit false
noncomputable section

open Finset Function
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.CenteredConnectors

abbrev Axis := Fin 4
abbrev Site := Axis → ℤ
abbrev Rank := Equiv.Perm Axis
abbrev Choice := Site × Rank

/-- Sites on the connector to z, including both endpoints. -/
def Visits (z : Site) (r : Rank) (x : Site) : Prop :=
  ∀ i, ((0 ≤ x i ∧ x i ≤ z i) ∨ (z i ≤ x i ∧ x i ≤ 0)) ∧
    (x i ≠ 0 → ∀ j, r j < r i → x j = z j)

def shell (x : Site) : ℤ := ∑ i, |x i|

private theorem shell_lt {x y z : Site} {r : Rank}
    (hx : Visits z r x) (hy : Visits z r y) (i : Axis) (hi : |x i| < |y i|) :
    shell x < shell y := by
  refine sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ _, hi⟩
  rcases lt_trichotomy (r j) (r i) with h|h|h
  · have hj := (hy i).2 (by intro h0; rw [h0, abs_zero] at hi; exact (abs_nonneg _).not_gt hi) j h
    have := (hx j).1
    simp only [abs_eq_max_neg] at *
    omega
  · exact (r.injective h ▸ hi.le : |x j| ≤ |y j|)
  · by_cases hj : x j = 0
    · simp [hj]
    have := (hx j).2 hj i h
    have := (hy i).1
    simp only [abs_eq_max_neg] at *
    omega

/-- The connector cannot return to a shell it has left. -/
theorem one_per_shell {x y z : Site} {r : Rank}
    (hx : Visits z r x) (hy : Visits z r y) (h : shell x = shell y) : x = y := by
  ext i
  have he : |x i| = |y i| := by
    rcases lt_trichotomy |x i| |y i| with hl|he|hg
    · exact (h.not_lt (shell_lt hx hy i hl)).elim
    · exact he
    · exact (h.symm.not_lt (shell_lt hy hx i hg)).elim
  have := (hx i).1
  have := (hy i).1
  simp only [abs_eq_max_neg] at he
  omega

def turn (x : Site) : Site := fun i =>
  if i = 0 then -x (i - 1) else x (i - 1)

private lemma turn_four (x : Site) : turn^[4] x = -x := by
  funext i
  fin_cases i <;> change -x _ = -x _ <;> rfl

private lemma turn_eight (x : Site) : turn^[8] x = x := by
  rw [show 8 = 4+4 by rfl, iterate_add_apply, turn_four, turn_four, neg_neg]

private lemma turn_injective : Injective turn := by
  intro x y he
  rw [← turn_eight x, ← turn_eight y, iterate_succ_apply, he]
  rfl

private lemma period {x : Site} (hx : x ≠ 0) : minimalPeriod turn x = 8 := by
  have he : IsPeriodicPt turn 8 x := turn_eight x
  have hn : ¬ minimalPeriod turn x ∣ 4 := by
    intro hd
    have hh : turn^[4] x = x := (isPeriodicPt_minimalPeriod turn x).trans_dvd hd
    rw [turn_four] at hh
    apply hx
    funext i
    have hi : -x i = x i := congrFun hh i
    change x i = 0
    omega
  have hdiv := he.minimalPeriod_dvd
  generalize minimalPeriod turn x = n at *
  have : n ≤ 8 := Nat.le_of_dvd (by decide) hdiv
  interval_cases n <;> first | rfl | contradiction

theorem turn_orbit {x : Site} (hx : x ≠ 0) :
    Injective (fun j : Fin 8 => turn^[j.1] x) := by
  intro i j h
  exact Fin.ext (iterate_injOn_Iio_minimalPeriod (f := turn) (x := x)
    (show i.1 < minimalPeriod turn x from (period hx).symm ▸ i.2)
    (show j.1 < minimalPeriod turn x from (period hx).symm ▸ j.2) h)

private lemma shell_turn (x : Site) : shell (turn x) = shell x := by
  apply Fintype.sum_equiv (Equiv.subRight 1)
  intro i
  simp only [turn, Equiv.subRight_apply]
  split <;> simp

private lemma shell_iterate (x : Site) (j : ℕ) : shell (turn^[j] x) = shell x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply', shell_turn, ih]

def tile (k : ℕ) : Finset Site :=
  Fintype.piFinset fun _ => Icc (-(k:ℤ)) k

def paths (k : ℕ) : Finset Choice := tile k ×ˢ univ

theorem tile_card (k : ℕ) : #(tile k) = (2*k+1)^4 := by
  simp only [tile, Fintype.card_piFinset, Int.card_Icc, prod_const, card_univ,
    Fintype.card_fin, Axis]
  congr 1
  omega

theorem paths_card (k : ℕ) : #(paths k) = (2*k+1)^4 * 24 := by
  rw [paths, card_product, tile_card, card_univ, Fintype.card_perm, Fintype.card_fin]
  rfl

theorem mem_tile {k : ℕ} {x : Site} :
    x ∈ tile k ↔ ∀ i, -(k:ℤ) ≤ x i ∧ x i ≤ k := by
  simp only [tile, Fintype.mem_piFinset, mem_Icc]

def moved (k : ℕ) : Finset Choice := ((tile k).erase 0) ×ˢ univ

theorem moved_card (k : ℕ) : #(moved k) = ((2*k+1)^4 - 1) * 24 := by
  have hm : (0 : Site) ∈ tile k := mem_tile.mpr (by simp)
  rw [moved, card_product, card_erase_of_mem hm, tile_card, card_univ,
    Fintype.card_perm, Fintype.card_fin]
  rfl

theorem mem_moved {k : ℕ} {p : Choice} :
    p ∈ moved k ↔ p.1 ≠ 0 ∧ p.1 ∈ tile k := by
  simp [moved]

def hitting (k : ℕ) (x : Site) :=
  (moved k).filter (fun p => Visits p.1 p.2 x)

private lemma visits_turn {z x : Site} {r : Rank} (h : Visits z r x) :
    Visits (turn z) (r * Equiv.subRight 1) (turn x) := by
  intro i
  constructor
  · have := (h (i-1)).1
    unfold turn
    split <;> omega
  · intro hn j hj
    have hu : x (i-1) ≠ 0 := by
      intro he
      simp [turn, he] at hn
    have he := (h (i-1)).2 hu (j-1) hj
    simp [turn, he]

private lemma hitting_le (k : ℕ) (x : Site) : #(hitting k x) ≤ #(hitting k (turn x)) := by
  refine card_le_card_of_injOn (fun p => (turn p.1, p.2 * Equiv.subRight 1)) ?_ ?_
  · intro p hp
    obtain ⟨hp, hv⟩ := mem_filter.mp hp
    obtain ⟨hn, ht⟩ := mem_moved.mp hp
    refine mem_filter.mpr ⟨mem_moved.mpr ⟨?_, ?_⟩, visits_turn hv⟩
    · have h0 : turn 0 = 0 := by ext; simp [turn]
      exact fun he => hn (turn_injective (he.trans h0.symm))
    · apply mem_tile.mpr
      intro i
      have := mem_tile.mp ht (i-1)
      change -(k:ℤ) ≤ turn p.1 i ∧ turn p.1 i ≤ k
      unfold turn
      split <;> omega
  · intro p _ q _ he
    exact Prod.ext (turn_injective (congrArg Prod.fst he))
      (mul_right_cancel (congrArg Prod.snd he))

theorem hitting_eq (k : ℕ) (x : Site) (j : Fin 8) :
    #(hitting k (turn^[j.val] x)) = #(hitting k x) := by
  have hm : Monotone (fun n => #(hitting k (turn^[n] x))) := by
    refine monotone_nat_of_le_succ (fun i => ?_)
    rw [iterate_succ_apply']
    exact hitting_le k _
  have hu := hm (show j.val ≤ 8 from j.isLt.le)
  dsimp only at hu
  rw [turn_eight] at hu
  exact le_antisymm hu (hm (Nat.zero_le _))

def encounters (x : Site) (p : Choice) :=
  univ.filter (fun j : Fin 8 => Visits p.1 p.2 (turn^[j.val] x))

theorem encounters_le_one {x : Site} (hx : x ≠ 0) (p : Choice) :
    #(encounters x p) ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  apply turn_orbit hx
  exact one_per_shell (mem_filter.mp hi).2 (mem_filter.mp hj).2
    ((shell_iterate x i).trans (shell_iterate x j).symm)

theorem encounter_total (k : ℕ) (x : Site) :
    ∑ p ∈ moved k, #(encounters x p) = 8 * #(hitting k x) := by
  simp only [encounters, card_filter]
  rw [sum_comm]
  change ∑ j : Fin 8, ∑ p ∈ moved k, (if Visits p.1 p.2 (turn^[j.val] x)
    then 1 else 0) = _
  simp_rw [← card_filter]
  change ∑ j : Fin 8, #(hitting k (turn^[j.val] x)) = _
  simp [hitting_eq]

/-- At most one eighth of the nonconstant connectors visit a given nonzero site. -/
theorem connector_bound (k : ℕ) {x : Site} (hx : x ≠ 0) :
    8 * #(hitting k x) ≤ ((2*k+1)^4 - 1) * 24 := by
  rw [← moved_card, ← encounter_total]
  simpa using sum_le_sum (s := moved k) (fun p _ => encounters_le_one hx p)

/-- The order and displacement determine the path on either side of the
straight part. On the straight part, reaching x requires these transverse
coordinates, independently of the orientation. -/
def transverse (k : ℕ) (x : Site) (i : Axis) :=
  (paths k).filter (fun p => ∀ j, j ≠ i → p.1 j = x j)

theorem transverse_bound (k : ℕ) (x : Site) (i : Axis) :
    #(transverse k x i) ≤ (2*k+1) * 24 := by
  have hc : #(Icc (-(k:ℤ)) k ×ˢ (univ : Finset Rank)) = (2*k+1) * 24 := by
    rw [card_product, Int.card_Icc, card_univ, Fintype.card_perm, Fintype.card_fin]
    have he : (((k:ℤ)+1 - -k).toNat) = 2*k+1 := by omega
    rw [he]
    rfl
  rw [← hc]
  refine card_le_card_of_injOn (fun p => (p.1 i, p.2)) ?_ ?_
  · intro p hp
    have hm := mem_product.mp (mem_filter.mp hp).1
    exact mem_product.mpr ⟨mem_Icc.mpr (mem_tile.mp hm.1 i), mem_univ _⟩
  · intro p hp q hq he
    obtain ⟨hl,hr⟩ := Prod.mk.inj he
    refine Prod.ext (funext fun j => ?_) hr
    by_cases hj : j = i
    · subst j
      exact hl
    · exact ((mem_filter.mp hp).2 j hj).trans ((mem_filter.mp hq).2 j hj).symm

def step (i : Axis) (s : ℤ) : Site := fun j => if j = i then s else 0

def first : Site := step 0 1

def direction (j : Fin 8) := turn^[j.1] first

theorem first_ne : first ≠ 0 := by
  intro he
  exact one_ne_zero (show (1:ℤ) = 0 from congrFun he 0)

private lemma signed_axis (i : Axis) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ j : Fin 8, direction j = step i s := by
  rcases hs with rfl|rfl <;> fin_cases i <;> decide

private lemma first_encounter {p : Choice} (hp : p.1 ≠ 0) : (encounters first p).Nonempty := by
  have hn : (univ.filter (fun i => p.1 i ≠ 0)).Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hl⟩ := exists_min_image _ p.2 hn
  have hu := (mem_filter.mp hi).2
  obtain ⟨s,hs,hs'⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ((0 ≤ s ∧ s ≤ p.1 i) ∨ (p.1 i ≤ s ∧ s ≤ 0)) := by
    rcases lt_or_gt_of_ne hu with h|h
    · exact ⟨-1,Or.inr rfl,by omega⟩
    · exact ⟨1,Or.inl rfl,by omega⟩
  obtain ⟨j,hj⟩ := signed_axis i hs
  refine ⟨j,mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  change Visits p.1 p.2 (direction j)
  rw [hj]
  intro a
  by_cases ha : a = i
  · subst a
    refine ⟨by simpa [step] using hs',fun _ b hb => ?_⟩
    have hb' : b ≠ i := fun h => hb.ne (congrArg p.2 h)
    have hz : p.1 b = 0 := by
      by_contra h
      exact hb.not_ge (hl b (mem_filter.mpr ⟨mem_univ _,h⟩))
    simp [step, hb', hz]
  · simp [step, ha]
    omega

/-- The nonzero displacement count is shared equally by the eight
initial oriented edges. The count includes all twenty-four orders. -/
theorem departure_count (k : ℕ) (j : Fin 8) :
    #(hitting k (direction j)) = 3 * ((2*k+1)^4 - 1) := by
  have he (p : Choice) (hp : p ∈ moved k) : #(encounters first p) = 1 :=
    le_antisymm (encounters_le_one first_ne p)
      (card_pos.mpr (first_encounter (mem_moved.mp hp).1))
  have hs := encounter_total k first
  rw [sum_eq_card_nsmul he, moved_card, smul_eq_mul] at hs
  rw [direction, hitting_eq]
  omega

/-- Count a joint endpoint twice. The bound is uniform for all odd sides
at least three, and includes all translates of either orientation. -/
theorem off_center_count {k : ℕ} (hk : 1 ≤ k) {x : Site} (hx : x ≠ 0) (i : Axis) :
    81 * (#(hitting k x) + #(transverse k x i)) ≤ 13 * #(paths k) := by
  have hh := connector_bound k hx
  have ht := transverse_bound k x i
  have hu : 648 * (2*k+1) ≤ 23 * (2*k+1)^4 + 81 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
    have h : 23 * (2*(1+m)+1)^4 + 81 =
        648 * (2*(1+m)+1) + (368*m^4 + 2208*m^3 + 4968*m^2 + 3672*m) := by ring
    exact h.symm ▸ Nat.le_add_right _ _
  rw [paths_card]
  omega

/-- On the opposite axial translates the straight part returns to the
center and cancels the first departure. -/
def reversals (k : ℕ) (i : Axis) (s : ℤ) : Finset Choice :=
  ((Icc 1 (k:ℤ)).image (fun n => step i (s*n))) ×ˢ univ

theorem reversal_count (k : ℕ) (i : Axis) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    #(reversals k i s) = k * 24 := by
  have hi : Injective (fun n : ℤ => step i (s*n)) := by
    intro m n he
    have h := congrFun he i
    rcases hs with rfl|rfl <;> simpa [step] using h
  rw [reversals, card_product, card_image_of_injective _ hi, Int.card_Icc,
    card_univ, Fintype.card_perm, Fintype.card_fin, add_sub_cancel_right,
    Int.toNat_natCast]
  rfl

theorem reversal_departure (k : ℕ) (i : Axis) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    reversals k i s ⊆ hitting k (step i s) := by
  intro p hp
  obtain ⟨n,hn,he⟩ := mem_image.mp (mem_product.mp hp).1
  obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
  refine mem_filter.mpr ⟨mem_moved.mpr ⟨?_, ?_⟩, ?_⟩
  · intro hn'
    have h := congrFun (he.trans hn') i
    rcases hs with rfl|rfl <;> simp [step] at h <;> omega
  · rw [← he]
    apply mem_tile.mpr
    intro a
    rcases hs with rfl|rfl <;> by_cases ha : a = i <;> simp [step, ha] <;> omega
  · rw [← he]
    intro a
    by_cases ha : a = i
    · subst a
      refine ⟨?_, fun _ j hj => ?_⟩
      · rcases hs with rfl|rfl <;> simp [step] <;> omega
      · have : j ≠ i := fun h => hj.ne (congrArg p.2 h)
        simp [step, this]
    · simp [step, ha]

end Mettapedia.QuantumTheory.YangMills.CenteredConnectors
