import Mettapedia.Combinatorics.WitnessRigidity.Covariance
import Mettapedia.Combinatorics.WitnessRigidity.Affine

/-!
# Rank one below three halves

An affine form is centered when its weighted average vanishes separately
over each assignment on the pivot. Work over the ternary field. If the
support is smaller than three halves of the minimum, the restrictions of
all centered affine forms to the support are proportional. More generally
one can impose zeros at selected points and deduct the resulting savings
from the excess over the minimum.

The proof uses the four directions in a ternary plane. A nontrivial
direction consumes at least a quarter of the pivot cells in its second
moment. Two such directions must interact on a double cell. The two
products gh and (g+h)(g-h) cannot both interact at the same double.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Y y x z : Finset ι}
variable {f g h : Finset ι → F} {i j : ι}

/-- Strictly below three halves of the minimum at this pivot. -/
def Thin (f : Finset ι → F) (Y : Finset ι) : Prop := 2 * weight f < 3 * 2^Y.card

/-- An affine observable orthogonal to functions of the observed bits. -/
structure Centered (f : Finset ι → F) (Y : Finset ι) (g : Finset ι → F) : Prop where
  linear : LinearForm g
  zero : ∀ y ⊆ Y, face (fun x => f x * g x) Y y = 0

def Live (f g : Finset ι → F) : Prop := ∃ x, f x ≠ 0 ∧ g x ≠ 0

/-- Unnormalized conditional bilinear form. -/
def pairing (f : Finset ι → F) (Y : Finset ι) (g h : Finset ι → F) :
    Finset ι → F := face (fun x => f x * g x * h x) Y

omit [Fintype ι] [DecidableEq ι] in
theorem not_live (hl : ¬ Live f g) (hx : f x ≠ 0) : g x = 0 := by
  by_contra hn
  exact hl ⟨x,hx,hn⟩

theorem Centered.sub (hg : Centered f Y g) (hh : Centered f Y h) :
    Centered f Y (fun x => g x - h x) := by
  refine ⟨hg.linear.sub hh.linear, ?_⟩
  intro y hy
  simp only [face, mul_sub, sum_sub_distrib]
  exact sub_eq_zero.mpr ((hg.zero y hy).trans (hh.zero y hy).symm)

theorem Centered.add (hg : Centered f Y g) (hh : Centered f Y h) :
    Centered f Y (fun x => g x + h x) := by
  constructor
  · obtain ⟨a,b,e⟩ := hg.linear
    obtain ⟨c,d,k⟩ := hh.linear
    exact ⟨a+c, fun i => b i+d i, by intro x; dsimp; rw [e,k,sum_add_distrib]; ring⟩
  intro y hy
  simp only [face, mul_add, sum_add_distrib]
  change face (fun x => f x * g x) Y y + face (fun x => f x * h x) Y y = 0
  rw [hg.zero y hy, hh.zero y hy, add_zero]

theorem pairing_sum (f : Finset ι → F) (Y y : Finset ι) (g h : Finset ι → F) :
    pairing f Y g h y = ∑ x ∈ cell f Y y, f x * (g x * h x) := by
  unfold pairing
  simp_rw [mul_assoc]
  exact face_mul ..

theorem Pivot.pairing_lower (p : Pivot f Y) (hg : Centered f Y g) (hh : Centered f Y h)
    (hu : 0 < weight (pairing f Y g h)) : 2^Y.card ≤ 4 * weight (pairing f Y g h) := by
  have v := ((p.lower.mul_linear hg.linear).mul_linear hh.linear).project Y
  have hv := v.minimum hu
  have := pow_pred Y.card
  have := pow_pred (Y.card - 1)
  unfold pairing at *
  omega

theorem Pivot.double_sign (p : Pivot f Y) (hy : y ⊆ Y)
    (e : cell f Y y = {x,z}) (ne : x ≠ z) : f x = f z := by
  have hx : f x ≠ 0 := (mem_cell.mp (show x ∈ cell f Y y by simp [e])).1
  have hz : f z ≠ 0 := (mem_cell.mp (show z ∈ cell f Y y by simp [e])).1
  have hs := p.face_ne hy
  rw [face_eq_sum, e, sum_pair ne] at hs
  exact (show ∀ a b : F, a ≠ 0 → b ≠ 0 → a+b ≠ 0 → a=b by decide) _ _ hx hz hs

theorem Centered.single (hg : Centered f Y g) (hy : y ⊆ Y) (e : cell f Y y = {x}) :
    g x = 0 := by
  have h := hg.zero y hy
  rw [face_mul, e, sum_singleton] at h
  exact (mul_eq_zero.mp h).resolve_left (mem_cell.mp (show x ∈ cell f Y y by simp [e])).1

theorem Centered.double (hg : Centered f Y g) (p : Pivot f Y) (hy : y ⊆ Y)
    (e : cell f Y y = {x,z}) (ne : x ≠ z) : g z = -g x := by
  have h := hg.zero y hy
  rw [face_mul, e, sum_pair ne, p.double_sign hy e ne, ← mul_add] at h
  have hz : f z ≠ 0 := (mem_cell.mp (show z ∈ cell f Y y by simp [e])).1
  exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp h).resolve_left hz)

theorem Centered.pairing_double (hg : Centered f Y g) (hh : Centered f Y h) (p : Pivot f Y)
    (hy : y ⊆ Y) (e : cell f Y y = {x,z}) (ne : x ≠ z) :
    pairing f Y g h y = face f Y y * (g x * h x) := by
  rw [pairing_sum, face_eq_sum, e, sum_pair ne, sum_pair ne,
    hg.double p hy e ne, hh.double p hy e ne, neg_mul_neg, add_mul]

theorem Centered.pairing_single (hg : Centered f Y g) (hy : y ⊆ Y)
    (hc : (cell f Y y).card = 1) (h : Finset ι → F) : pairing f Y g h y = 0 := by
  obtain ⟨x,e⟩ := card_eq_one.mp hc
  rw [pairing_sum, e, sum_singleton, hg.single hy e, zero_mul, mul_zero]

variable {D : Finset (Finset ι)}

/-- In each cell, a centered form zero on D can contribute at most one
less than the size of the cell to a residual of vanishing second moment.
Every prescribed zero beyond the first reduces this bound by one. -/
def allowance (f : Finset ι → F) (Y : Finset ι) (D : Finset (Finset ι)) (y : Finset ι) :=
  min ((cell f Y y).card - 1) ((cell f Y y) \ D).card

structure RestrictedPivot (f : Finset ι → F) (Y : Finset ι) (D : Finset (Finset ι)) :
    Prop extends Pivot f Y where
  bound : 2 * ∑ y ∈ Y.powerset, allowance f Y D y < 2 ^ Y.card

def ZeroOn (D : Finset (Finset ι)) (g : Finset ι → F) : Prop := ∀ x ∈ D, g x = 0

omit [Fintype ι] [DecidableEq ι] in
theorem zeroOn_empty (g : Finset ι → F) : ZeroOn ∅ g := by simp [ZeroOn]

omit [Fintype ι] [DecidableEq ι] in
theorem ZeroOn.add (zg : ZeroOn D g) (zh : ZeroOn D h) : ZeroOn D (fun x => g x + h x) :=
  fun x hx => by dsimp; rw [zg x hx,zh x hx,zero_add]

omit [Fintype ι] [DecidableEq ι] in
theorem ZeroOn.sub (zg : ZeroOn D g) (zh : ZeroOn D h) : ZeroOn D (fun x => g x - h x) :=
  fun x hx => by dsimp; rw [zg x hx,zh x hx,sub_self]

theorem Pivot.unrestricted (p : Pivot f Y) (t : Thin f Y) : RestrictedPivot f Y ∅ := by
  refine ⟨p,?_⟩
  have hc := sum_le_sum (s := Y.powerset) (fun u hu =>
    show allowance f Y ∅ u + 1 ≤ (cell f Y u).card from
      (Nat.add_le_add_right (min_le_left _ _) 1).trans
        (by have := card_pos.mpr (p.nonempty (mem_powerset.mp hu)); omega))
  rw [sum_add_distrib, sum_cell_card, sum_const_nat (m := 1) (fun _ _ => rfl),
    card_powerset] at hc
  unfold Thin at t
  omega

theorem ZeroOn.cell_subset (zg : ZeroOn D g) (f : Finset ι → F) (Y y : Finset ι) :
    cell (fun x => f x * g x) Y y ⊆ cell f Y y \ D := by
  intro a ha
  obtain ⟨hu,he⟩ := mem_cell.mp ha
  exact mem_sdiff.mpr ⟨mem_cell.mpr ⟨fun h₀ => hu (by simp [h₀]), he⟩,
    fun ha => hu (by simp [zg a ha])⟩

theorem Centered.room (hg : Centered f Y g) (zg : ZeroOn D g) (hy : y ⊆ Y)
    (ha : pairing f Y g h y ≠ 0) : 2 ≤ (cell f Y y \ D).card := by
  let k := fun x => f x * g x
  have hp : (cell k Y y).Nonempty := by
    by_contra hn
    apply ha
    change face (fun x => k x * h x) Y y = 0
    rw [face_mul,not_nonempty_iff_eq_empty.mp hn,sum_empty]
  have ne : (cell k Y y).card ≠ 1 := by
    intro he
    obtain ⟨a,ha⟩ := card_eq_one.mp he
    have hu : k a ≠ 0 := (mem_cell.mp (show a ∈ cell k Y y by simp [ha])).1
    have hz : face k Y y = 0 := hg.zero y hy
    rw [face_eq_sum,ha,sum_singleton] at hz
    exact hu hz
  have := card_pos.mpr hp
  exact (show 2 ≤ (cell k Y y).card by omega).trans (card_le_card (zg.cell_subset ..))

theorem RestrictedPivot.self_live (p : RestrictedPivot f Y D) (zg : ZeroOn D g)
    (hg : Centered f Y g) (lg : Live f g) :
    0 < weight (pairing f Y g g) := by
  by_contra hn
  let k := fun x => f x * g x
  have bound (z : Finset ι) (hz : z ∈ Y.powerset) :
      (cell k Y z).card ≤ allowance f Y D z := by
    have hu := zg.cell_subset f Y z
    refine le_min ?_ (card_le_card hu)
    have hs : cell k Y z ⊆ cell f Y z := hu.trans sdiff_subset
    by_contra! hle
    have eq := eq_of_subset_of_card_le hs (by omega)
    have he (a) (ha : a ∈ cell f Y z) : g a * g a = 1 := by
      rw [← eq] at ha
      have ne : g a ≠ 0 := fun h₀ => (mem_cell.mp ha).1 (by simp [k,h₀])
      exact (show ∀ u : F, u ≠ 0 → u*u = 1 by decide) _ ne
    apply hn
    rw [weight_pos]
    refine ⟨z, ?_⟩
    rw [pairing_sum, sum_congr rfl (g := f) (fun a ha => by rw [he a ha, mul_one]),
      ← face_eq_sum]
    exact p.face_ne (mem_powerset.mp hz)
  have hc := sum_le_sum bound
  rw [sum_cell_card] at hc
  unfold k at hc
  obtain ⟨u,hu,gu⟩ := lg
  have hk : 0 < weight k := weight_pos.mpr ⟨u, mul_ne_zero hu gu⟩
  have := (p.lower.mul_linear hg.linear).minimum hk
  have := pow_pred Y.card
  have := p.bound
  omega

/-- Two nonzero pairings must be simultaneously nonzero on some double fibre. -/
theorem Pivot.common_double_of_bound {g' h' : Finset ι → F} (p : Pivot f Y)
    (bound : 2 * ∑ y ∈ Y.powerset, min 2 (allowance f Y D y) < 2 ^ Y.card)
    (zg : ZeroOn D g) (zg' : ZeroOn D g')
    (hg : Centered f Y g) (hh : Centered f Y h) (hg' : Centered f Y g') (hh' : Centered f Y h')
    (ha : 0 < weight (pairing f Y g h)) (hb : 0 < weight (pairing f Y g' h')) :
    ∃ y ⊆ Y, (cell f Y y).card = 2 ∧ pairing f Y g h y ≠ 0 ∧ pairing f Y g' h' y ≠ 0 := by
  by_contra! hn
  have cap (u) (hu : u ∈ Y.powerset) :
      (if pairing f Y g h u ≠ 0 then 1 else 0 : ℕ) +
      (if pairing f Y g' h' u ≠ 0 then 1 else 0 : ℕ) ≤ min 2 (allowance f Y D u) := by
    have hy := mem_powerset.mp hu
    specialize hn u hy
    have := card_le_card (sdiff_subset (s := cell f Y u) (t := D))
    unfold allowance
    split_ifs with a b
    · have h₂ : (cell f Y u).card ≠ 2 := fun e => b (hn e a)
      have := hg.room zg hy a
      omega
    · have := hg.room zg hy a
      omega
    · have := hg'.room zg' hy (h := h') (by assumption)
      omega
    · exact Nat.zero_le _
  have hc := sum_le_sum cap
  rw [sum_add_distrib, sum_presence (pairing f Y g h) Y (fun _ he => face_zero_outside _ he),
    sum_presence (pairing f Y g' h') Y (fun _ he => face_zero_outside _ he)] at hc
  have := p.pairing_lower hg hh ha
  have := p.pairing_lower hg' hh' hb
  omega

theorem RestrictedPivot.truncated (p : RestrictedPivot f Y D) :
    2 * ∑ y ∈ Y.powerset, min 2 (allowance f Y D y) < 2 ^ Y.card :=
  lt_of_le_of_lt (Nat.mul_le_mul_left _ (sum_le_sum fun _ _ => min_le_right _ _)) p.bound

theorem RestrictedPivot.common_double {g' h' : Finset ι → F} (p : RestrictedPivot f Y D)
    (zg : ZeroOn D g) (zg' : ZeroOn D g')
    (hg : Centered f Y g) (hh : Centered f Y h) (hg' : Centered f Y g') (hh' : Centered f Y h')
    (ha : 0 < weight (pairing f Y g h)) (hb : 0 < weight (pairing f Y g' h')) :
    ∃ y ⊆ Y, (cell f Y y).card = 2 ∧ pairing f Y g h y ≠ 0 ∧ pairing f Y g' h' y ≠ 0 :=
  p.common_double_of_bound p.truncated zg zg' hg hh hg' hh' ha hb

theorem RestrictedPivot.mixed_live (p : RestrictedPivot f Y D)
    (zg : ZeroOn D g) (zh : ZeroOn D h)
    (hg : Centered f Y g) (hh : Centered f Y h) (lg : Live f g) (lh : Live f h) :
    0 < weight (pairing f Y g h) := by
  obtain ⟨u,hu,hc,ha,hb⟩ := p.common_double zg zh hg hg hh hh
    (p.self_live zg hg lg) (p.self_live zh hh lh)
  obtain ⟨a,b,ne,e⟩ := card_eq_two.mp hc
  rw [hg.pairing_double hg p.toPivot hu e ne] at ha
  rw [hh.pairing_double hh p.toPivot hu e ne] at hb
  have ag : g a ≠ 0 := fun h₀ => ha (by rw [h₀,zero_mul,mul_zero])
  have ah : h a ≠ 0 := fun h₀ => hb (by rw [h₀,zero_mul,mul_zero])
  refine weight_pos.mpr ⟨u, ?_⟩
  rw [hg.pairing_double hh p.toPivot hu e ne]
  exact mul_ne_zero (p.face_ne hu) (mul_ne_zero ag ah)

/-- Rank at most one for restrictions of the space of centered affine forms. -/
theorem Pivot.rank_one_of_mixed (p : Pivot f Y)
    (bound : 2 * ∑ y ∈ Y.powerset, min 2 (allowance f Y D y) < 2 ^ Y.card)
    (mix : ∀ {g h}, ZeroOn D g → ZeroOn D h → Centered f Y g → Centered f Y h →
      Live f g → Live f h → 0 < weight (pairing f Y g h))
    (zg : ZeroOn D g) (zh : ZeroOn D h)
    (hg : Centered f Y g) (hh : Centered f Y h) (lg : Live f g) (lh : Live f h) :
    (∀ x, f x ≠ 0 → g x = h x) ∨ (∀ x, f x ≠ 0 → g x = -h x) := by
  by_cases ls : Live f (fun x => g x - h x)
  · by_cases la : Live f (fun x => g x + h x)
    · obtain ⟨u,hu,hc,ha,hb⟩ := p.common_double_of_bound bound zg (zg.add zh) hg hh (hg.add hh) (hg.sub hh)
        (mix zg zh hg hh lg lh)
        (mix (zg.add zh) (zg.sub zh) (hg.add hh) (hg.sub hh) la ls)
      obtain ⟨a,b,ne,e⟩ := card_eq_two.mp hc
      rw [hg.pairing_double hh p hu e ne] at ha
      rw [(hg.add hh).pairing_double (hg.sub hh) p hu e ne] at hb
      have ag : g a ≠ 0 := fun h₀ => ha (by rw [h₀,zero_mul,mul_zero])
      have ah : h a ≠ 0 := fun h₀ => ha (by rw [h₀,mul_zero,mul_zero])
      exfalso
      apply hb
      rcases slope_sign _ _ ag ah with he|he <;> simp [he]
    · exact Or.inr fun x hx => eq_neg_of_add_eq_zero_left (not_live la hx)
  · exact Or.inl fun x hx => sub_eq_zero.mp (not_live ls hx)

/-- Rank at most one for restrictions of the space of centered affine forms. -/
theorem RestrictedPivot.rank_one (p : RestrictedPivot f Y D)
    (zg : ZeroOn D g) (zh : ZeroOn D h)
    (hg : Centered f Y g) (hh : Centered f Y h) (lg : Live f g) (lh : Live f h) :
    (∀ x, f x ≠ 0 → g x = h x) ∨ (∀ x, f x ≠ 0 → g x = -h x) :=
  p.rank_one_of_mixed p.truncated p.mixed_live zg zh hg hh lg lh

theorem Pivot.self_live (p : Pivot f Y) (t : Thin f Y) (hg : Centered f Y g) (lg : Live f g) :
    0 < weight (pairing f Y g g) :=
  (p.unrestricted t).self_live (zeroOn_empty _) hg lg

/-- Two nonzero pairings must be simultaneously nonzero on some double fibre. -/
theorem Pivot.common_double {g' h' : Finset ι → F} (p : Pivot f Y) (t : Thin f Y)
    (hg : Centered f Y g) (hh : Centered f Y h) (hg' : Centered f Y g') (hh' : Centered f Y h')
    (ha : 0 < weight (pairing f Y g h)) (hb : 0 < weight (pairing f Y g' h')) :
    ∃ y ⊆ Y, (cell f Y y).card = 2 ∧ pairing f Y g h y ≠ 0 ∧ pairing f Y g' h' y ≠ 0 :=
  (p.unrestricted t).common_double (zeroOn_empty _) (zeroOn_empty _) hg hh hg' hh' ha hb

theorem Pivot.mixed_live (p : Pivot f Y) (t : Thin f Y)
    (hg : Centered f Y g) (hh : Centered f Y h) (lg : Live f g) (lh : Live f h) :
    0 < weight (pairing f Y g h) :=
  (p.unrestricted t).mixed_live (zeroOn_empty _) (zeroOn_empty _) hg hh lg lh

/-- Rank at most one for restrictions of the space of centered affine forms. -/
theorem Pivot.rank_one (p : Pivot f Y) (t : Thin f Y)
    (hg : Centered f Y g) (hh : Centered f Y h) (lg : Live f g) (lh : Live f h) :
    (∀ x, f x ≠ 0 → g x = h x) ∨ (∀ x, f x ≠ 0 → g x = -h x) :=
  (p.unrestricted t).rank_one (zeroOn_empty _) (zeroOn_empty _) hg hh lg lh

end Mettapedia.Combinatorics.WitnessRigidity
