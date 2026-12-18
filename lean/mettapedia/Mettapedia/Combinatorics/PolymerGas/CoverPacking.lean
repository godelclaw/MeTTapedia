import Mettapedia.Combinatorics.PolymerGas.CoverBox

/-!
# Packing weights for merging centers

Count separated subfamilies at successive powers of the block side.
Projection shifts the counts by one scale. At the last scale each
packed point with a nearby neighbor has a distinct witness outside
the packing. This supplies a saving proportional to the number of
crowded centers, with no dimension or volume factor.
-/

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Mettapedia.Combinatorics.PolymerGas.CoverBox

variable {d : ℕ} {n : Fin d → ℕ} {r s : ℕ} {S T : Finset (Torus n)}

def Apart (r : ℕ) (T : Finset (Torus n)) :=
  ∀ x ∈ T, ∀ y ∈ T, y ∈ box r x → x = y

def packing (r : ℕ) (S : Finset (Torus n)) :=
  (S.powerset.filter (Apart r)).sup Finset.card

def crowded (r : ℕ) (S : Finset (Torus n)) :=
  S.filter fun x => ∃ y ∈ S, x ≠ y ∧ y ∈ box r x

theorem packed (r : ℕ) (S : Finset (Torus n)) :
    ∃ T ⊆ S, Apart r T ∧ T.card = packing r S := by
  have he : (S.powerset.filter (Apart r)).Nonempty :=
    ⟨∅, by simp [Apart]⟩
  obtain ⟨T,ht,hc⟩ := exists_mem_eq_sup _ he Finset.card
  exact ⟨T, mem_powerset.mp (mem_filter.mp ht).1, (mem_filter.mp ht).2, hc.symm⟩

theorem Apart.le (h : Apart r T) (ht : T ⊆ S) : T.card ≤ packing r S :=
  le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr ht,h⟩)

theorem packing_le (r : ℕ) (S : Finset (Torus n)) : packing r S ≤ S.card := by
  obtain ⟨T,ht,_,hc⟩ := packed r S
  rw [← hc]
  exact card_le_card ht

theorem packing_mono (hr : r ≤ s) (h : T ⊆ S) : packing s T ≤ packing r S := by
  obtain ⟨U,hu,ha,hc⟩ := packed s T
  have hh : Apart r U := fun x hx y hy he => ha x hx y hy (mono hr _ he)
  rw [← hc]
  exact hh.le (hu.trans h)

theorem packing_union (r : ℕ) (S T : Finset (Torus n)) :
    packing r (S ∪ T) ≤ packing r S + packing r T := by
  obtain ⟨U,hu,ha,hc⟩ := packed r (S ∪ T)
  have he (V : Finset (Torus n)) : (U ∩ V).card ≤ packing r V := by
    have hh : Apart r (U ∩ V) := fun x hx y hy => ha x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
    exact hh.le inter_subset_right
  rw [← hc, ← inter_eq_left.mpr hu, inter_union_distrib_left]
  exact (card_union_le _ _).trans (Nat.add_le_add (he _) (he _))

/-- The selected neighbors of crowded packed points are missing
from the packing. Their multiplicity is one by the triangle inequality. -/
theorem packing_crowded (hr : 2*r ≤ s) (S : Finset (Torus n)) :
    2 * packing s S + (crowded r S).card ≤ 2 * S.card := by
  obtain ⟨U,hu,ha,hc⟩ := packed s S
  let V := crowded r S ∩ U
  have hh (x : Torus n) (hx : x ∈ V) : ∃ y ∈ S, x ≠ y ∧ y ∈ box r x :=
    (mem_filter.mp (mem_inter.mp hx).1).2
  choose! f hf hn hb using hh
  have h₁ : V.card ≤ (S \ U).card := by
    apply card_le_card_of_injOn f
    · intro x hx
      exact mem_sdiff.mpr ⟨hf x hx, fun h => hn x hx
        (ha x (mem_inter.mp hx).2 _ h (mono (by omega : r ≤ s) x (hb x hx)))⟩
    · intro x hx y hy he
      have h := hb x hx
      rw [he] at h
      exact ha x (mem_inter.mp hx).2 y (mem_inter.mp hy).2
        (mono (by omega : r+r ≤ s) x (add h (symm (hb y hy))))
  have h₂ : (crowded r S \ U).card ≤ (S \ U).card :=
    card_le_card (sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _))
  have h₃ : (crowded r S \ U).card + V.card = (crowded r S).card :=
    card_sdiff_add_card_inter _ _
  rw [card_sdiff_of_subset hu] at h₁ h₂
  have := card_le_card hu
  omega

variable {b : ℕ} [NeZero b] [∀ i, NeZero (n i)] {z : Fine b n}
    {Z : Finset (Fine b n)} {Y : Finset (Torus n)}

theorem packing_cell (h : Y ⊆ Z.image (cell z)) (r : ℕ) :
    packing r Y ≤ packing (b*r) Z := by
  obtain ⟨U,hu,ha,hc⟩ := packed r Y
  choose! f hf he using fun x hx => mem_image.mp (h (hu (show x ∈ U from hx)))
  have hh : Apart (b*r) (U.image f) := by
    intro x hx y hy hxy
    obtain ⟨u,h₁,rfl⟩ := mem_image.mp hx
    obtain ⟨v,h₂,rfl⟩ := mem_image.mp hy
    have h₃ := cell_box z hxy
    rw [he u h₁,he v h₂] at h₃
    exact congrArg f (ha _ h₁ _ h₂ h₃)
  have he' : (U.image f).card = U.card :=
    card_image_of_injOn fun x hx y hy hxy =>
      (he x hx).symm.trans ((congrArg (cell z) hxy).trans (he y hy))
  rw [← hc, ← he']
  exact hh.le (image_subset_iff.mpr hf)

namespace Packing

/-- The budget per singleton is twice the base. The other half is
distributed uniformly over h scales and one possible fractional scale. -/
structure Budget where
  base : ℝ
  unit : ℝ
  tail : ℝ
  h : ℕ
  unit_nonneg : 0 ≤ unit
  tail_nonneg : 0 ≤ tail
  tail_le : tail ≤ unit
  small : 2 * unit ≤ base
  total : unit * h + tail = base

namespace Budget

variable (q p : Budget)

lemma nonneg : 0 ≤ q.base := le_trans (by linarith [q.unit_nonneg]) q.small

/-- A real width allows a fractional last scale. -/
def ofWidth (a w : ℝ) (ha : 0 ≤ a) (hw : 2 ≤ w) : Budget where
  base := a
  unit := a / w
  h := ⌊w⌋₊
  tail := a / w * (w - ⌊w⌋₊)
  unit_nonneg := div_nonneg ha (by linarith)
  tail_nonneg := mul_nonneg (div_nonneg ha (by linarith))
    (sub_nonneg.mpr (Nat.floor_le (by linarith)))
  tail_le := mul_le_of_le_one_right (div_nonneg ha (by linarith))
    (by linarith [Nat.lt_floor_add_one w])
  small := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_right hw ha]
  total := by
    rw [← mul_add, add_sub_cancel, div_mul_cancel₀ _ (by linarith)]

structure Follows (p q : Budget) : Prop where
  base : p.base ≤ q.base
  unit : p.unit ≤ q.unit
  h : p.h ≤ q.h
  tail : p.h = q.h → p.tail ≤ q.tail

theorem ofWidth_follows {a w a' w' : ℝ} (ha : 0 ≤ a) (hw : 2 ≤ w)
    (ha' : 0 ≤ a') (hw' : 2 ≤ w') (hl : a' ≤ a) (hr : w' ≤ w) (hu : a'/w' ≤ a/w) :
    (ofWidth a' w' ha' hw').Follows (ofWidth a w ha hw) := by
  refine ⟨hl,hu,Nat.floor_mono hr,?_⟩
  intro he
  change ⌊w'⌋₊ = ⌊w⌋₊ at he
  change a'/w' * (w'-⌊w'⌋₊) ≤ a/w * (w-⌊w⌋₊)
  refine mul_le_mul hu ?_ (sub_nonneg.mpr (Nat.floor_le (by linarith)))
    (div_nonneg ha (by linarith))
  rw [he]
  exact sub_le_sub_right hr _

def count (b h : ℕ) (Z : Finset (Torus n)) : ℝ :=
  ∑ i ∈ range h, (packing (b^i) Z : ℝ)

def price (b : ℕ) (Z : Finset (Torus n)) :=
  q.base * Z.card + q.unit * count b q.h Z + q.tail * packing (b^q.h) Z

omit [NeZero b] [∀ i, NeZero (n i)] in
theorem bounds (b : ℕ) (S : Finset (Torus n)) :
    q.base * S.card ≤ q.price b S ∧ q.price b S ≤ 2*q.base * S.card := by
  have hc : count b q.h S ≤ q.h * (S.card : ℝ) := by
    simpa [count] using sum_le_sum (s := range q.h)
      (fun i _ => Nat.cast_le (α := ℝ) |>.mpr (packing_le (b^i) S))
  unfold price
  refine ⟨le_add_of_le_of_nonneg (le_add_of_nonneg_right
    (mul_nonneg q.unit_nonneg (by unfold count; positivity)))
    (mul_nonneg q.tail_nonneg (by positivity)), ?_⟩
  have ht := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr
    (packing_le (b^q.h) S)) q.tail_nonneg
  linarith only [ht, mul_le_mul_of_nonneg_left hc q.unit_nonneg,
    congrArg (· * (S.card : ℝ)) q.total]

omit [NeZero b] [∀ i, NeZero (n i)] in
theorem singleton (b : ℕ) (x : Torus n) : q.price b {x} = 2*q.base := by
  have hp (s : ℕ) : packing s {x} = 1 := by
    have ha : Apart s {x} := by simp [Apart]
    exact le_antisymm (by simpa using packing_le s {x})
      (by simpa using ha.le (Subset.refl _))
  simp [price, count, hp]
  linarith only [q.total]

omit [NeZero b] [∀ i, NeZero (n i)] in
theorem union (b : ℕ) (S T : Finset (Torus n)) :
    q.price b (S ∪ T) ≤ q.price b S + q.price b T := by
  have hp (r : ℕ) : (packing r (S ∪ T) : ℝ) ≤ packing r S + (packing r T : ℝ) := by
    exact_mod_cast packing_union r S T
  have hc : count b q.h (S ∪ T) ≤ count b q.h S + count b q.h T := by
    unfold count
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => hp _
  have ht : ((S ∪ T).card : ℝ) ≤ (S.card : ℝ) + T.card := by
    exact_mod_cast card_union_le S T
  unfold price
  linarith only [mul_le_mul_of_nonneg_left ht q.nonneg, mul_le_mul_of_nonneg_left hc q.unit_nonneg,
    mul_le_mul_of_nonneg_left (hp (b^q.h)) q.tail_nonneg]

omit [NeZero b] [∀ i, NeZero (n i)] in
private theorem count_succ (b k : ℕ) (S : Finset (Torus n)) :
    count b (k+1) S = count b k S + packing (b^k) S := sum_range_succ _ _

omit [NeZero b] [∀ i, NeZero (n i)] in
private theorem count_mono {j k : ℕ} (hj : j ≤ k) (b : ℕ) (S : Finset (Torus n)) :
    count b j S ≤ count b k S :=
  sum_le_sum_of_subset_of_nonneg (range_mono hj) (fun _ _ _ => by positivity)

omit [NeZero b] [∀ i, NeZero (n i)] in
theorem decrease (hp : p.Follows q) (b : ℕ) (S : Finset (Torus n)) :
    p.price b S + (q.base-p.base)*S.card ≤ q.price b S := by
  have hh : p.unit * count b p.h S + p.tail * packing (b^p.h) S ≤
      q.unit * count b q.h S + q.tail * packing (b^q.h) S := by
    rcases hp.h.eq_or_lt with he|hl
    · rw [he]
      exact add_le_add (mul_le_mul_of_nonneg_right hp.unit (by unfold count; positivity))
        (mul_le_mul_of_nonneg_right (hp.tail he) (Nat.cast_nonneg _))
    apply le_add_of_le_of_nonneg _ (mul_nonneg q.tail_nonneg (Nat.cast_nonneg _))
    calc
      _ ≤ p.unit * count b (p.h+1) S := by
        rw [count_succ, mul_add]
        exact add_le_add_right (mul_le_mul_of_nonneg_right p.tail_le (Nat.cast_nonneg _)) _
      _ ≤ _ := mul_le_mul hp.unit (count_mono hl b S) (by unfold count; positivity)
        q.unit_nonneg
  unfold price
  linarith only [hh]

theorem shift (h : Y ⊆ Z.image (cell z)) (j : ℕ) :
    count b j Y + packing 1 Z ≤ count b j Z + packing (b^j) Z := by
  induction j with
  | zero => simp [count]
  | succ j ih =>
    rw [count_succ, count_succ, pow_succ']
    have hv : (packing (b^j) Y : ℝ) ≤ packing (b*b^j) Z := by
      exact_mod_cast packing_cell h (b^j)
    linarith only [ih,hv]

/-- At fixed budget, surviving projections receive both the saving
for lost cardinality and a saving for the local crowding of input sites. -/
theorem merge (h : Y ⊆ Z.image (cell z)) (hs : Apart 1 Y) (hr : 2*r ≤ b^q.h) :
    q.price b Y + (q.base - q.unit)*((Z.card : ℝ)-Y.card) +
      (q.unit/2) * (crowded r Z).card ≤ q.price b Z := by
  have ht : (Y.card : ℝ) ≤ packing 1 Z := by
    have hc := (hs.le (Subset.refl _)).trans (packing_cell h 1)
    exact_mod_cast hc.trans (packing_mono (Nat.le_mul_of_pos_left 1 (NeZero.pos b))
      (Subset.refl Z))
  have hk : (packing (b^q.h) Y : ℝ) ≤ packing (b^q.h) Z := by
    exact_mod_cast (packing_cell h _).trans (packing_mono
      (Nat.le_mul_of_pos_left _ (NeZero.pos b)) (Subset.refl Z))
  have hm : 2*(packing (b^q.h) Z : ℝ) + (crowded r Z).card ≤ 2*(Z.card : ℝ) := by
    exact_mod_cast packing_crowded hr Z
  unfold price
  linarith only [mul_le_mul_of_nonneg_left (shift h q.h) q.unit_nonneg,
    mul_le_mul_of_nonneg_left ht q.unit_nonneg, mul_le_mul_of_nonneg_left hk q.tail_nonneg,
    mul_le_mul_of_nonneg_left hm q.unit_nonneg]

/-- A step may keep any separated subset of the proposed projections,
then add arbitrary new centers. Both losses on old centers and the
change of budget are credited in the same inequality. -/
theorem update (hp : p.Follows q) (h : Y ⊆ Z.image (cell z))
    (hs : Apart 1 Y) (hr : 2*r ≤ b^q.h) (N : Finset (Torus n)) :
    p.price b (Y ∪ N) + (q.base-p.base)*(Y ∪ N).card +
      (q.base-q.unit)*((Z.card : ℝ)-Y.card) + (q.unit/2)*(crowded r Z).card ≤
        q.price b Z + 2*q.base*N.card := by
  linarith only [q.decrease p hp b (Y ∪ N), q.merge h hs hr,
    q.union b Y N, (q.bounds b N).2]

section Schedule

open Real
variable {D D' : ℝ}

/-- The scale count can change at successive projections. With this
choice the last radius dominates the eighth power of a logarithm. -/
def width (b : ℕ) (D : ℝ) :=
  8 + 8 * log (1 + log (1+D)) / log b

omit [NeZero b] in
lemma width_lower (hb : 1 ≤ log b) (hd : 0 ≤ D) : 8 ≤ width b D := by
  have hh : 0 ≤ log (1+D) := log_nonneg (by linarith)
  unfold width
  exact le_add_of_nonneg_right
    (div_nonneg (mul_nonneg (by norm_num) (log_nonneg (by linarith))) (by linarith))

omit [NeZero b] in
lemma width_mono (hb : 1 ≤ log b) (hd : 0 ≤ D') (h : D' ≤ D) :
    width b D' ≤ width b D := by
  have hh : 0 ≤ log (1+D') := log_nonneg (by linarith)
  have hl : 0 < log b := by linarith
  unfold width
  gcongr

private lemma log_step {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    x * (log y - log x) ≤ y - x := by
  have hy := hx.trans_le h
  have he := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne', le_sub_iff_add_le, le_div_iff₀ hx] at he
  linarith

omit [NeZero b] in
lemma unit_mono (hb : 1 ≤ log b) (hd : 0 ≤ D') (h : D' ≤ D) :
    D' / 2 / width b D' ≤ D / 2 / width b D := by
  have hp : 0 < 1+D' := by linarith
  have hl : 0 ≤ log (1+D') := log_nonneg (by linarith)
  have hj : 0 < 1+log (1+D') := by linarith
  have h₁ : 1+D' ≤ 1+D := by linarith
  have h₂ := log_le_log hp h₁
  have h₃ : 1+log (1+D') ≤ 1+log (1+D) := by linarith
  have h₄ := log_le_log hj h₃
  have h₅ : log (1+log (1+D)) - log (1+log (1+D')) ≤ log (1+D) - log (1+D') := by
    linarith only [log_step hj h₃, mul_nonneg hl (sub_nonneg.mpr h₄)]
  have he : D' * (log (1+log (1+D)) - log (1+log (1+D'))) ≤ D - D' := by
    linarith only [mul_le_mul_of_nonneg_left h₅ hd, log_step hp h₁, h₂]
  have hw := width_lower hb hd
  rw [div_le_div_iff₀ (by linarith) (by linarith [width_mono hb hd h])]
  have hx : D' * (width b D - width b D') ≤ 8*(D-D') := by
    unfold width
    rw [add_sub_add_left_eq_sub, ← sub_div, ← mul_div_assoc, div_le_iff₀ (by linarith)]
    linarith only [he, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hb)]
  linarith only [hx, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hw)]

omit [NeZero b] in
def schedule (hb : 1 ≤ log b) (hd : 0 ≤ D) :=
  ofWidth (D/2) (width b D) (by positivity) (by linarith [width_lower hb hd])

omit [NeZero b] in
theorem schedule_follows (hb : 1 ≤ log b) (hd : 0 ≤ D') (h : D' ≤ D) :
    (schedule hb hd).Follows (schedule hb (hd.trans h)) :=
  ofWidth_follows _ _ _ _ (by linarith) (width_mono hb hd h) (unit_mono hb hd h)

theorem radius (hb : 1 ≤ log b) (hd : 0 ≤ D) :
    (1+log (1+D))^8 ≤ (b : ℝ)^(schedule hb hd).h := by
  have hh : 0 ≤ log (1+D) := log_nonneg (by linarith)
  have hb' : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
  change (↑(8:ℕ) : ℝ) * log _ ≤ (⌊width b D⌋₊ : ℝ) * log b
  have hw := Nat.lt_floor_add_one (width b D)
  unfold width at hw
  have hw' := (div_lt_iff₀ (show 0 < log b by linarith)).mp (lt_sub_iff_add_lt'.mpr hw)
  push_cast
  unfold width
  linarith

/-- Uniform payment in units of the incoming reserve D, allowing a
smaller D' at the output. The rejected sites are counted by the
difference between the old and retained cardinalities. -/
theorem scheduled_update (hb : 1 ≤ log b) (hd : 0 ≤ D') (hle : D' ≤ D)
    (h : Y ⊆ Z.image (cell z)) (hs : Apart 1 Y)
    (hr : 2*(r : ℝ) ≤ (1+log (1+D))^8) (N : Finset (Torus n)) :
    (schedule hb hd).price b (Y ∪ N) + (D-D')/2 * (Y ∪ N).card +
      D/4*((Z.card : ℝ)-Y.card) + D/(4 * width b D)*(crowded r Z).card ≤
        (schedule hb (hd.trans hle)).price b Z + D*N.card := by
  let a := schedule hb (hd.trans hle)
  have he : 2*r ≤ b^a.h := by exact_mod_cast hr.trans (radius hb (hd.trans hle))
  have hk := update a _ (schedule_follows hb hd hle) h hs he N
  have hh : (Y.card : ℝ) ≤ Z.card := by exact_mod_cast (card_le_card h).trans card_image_le
  have hu : D / 4 ≤ a.base - a.unit := by
    have := a.small
    change 2 * a.unit ≤ D/2 at this
    change D/4 ≤ D/2 - a.unit
    linarith
  rw [show D/(4 * width b D) = a.unit / 2 by
    change _ = (D/2/width b D)/2
    have hw : 0 < width b D := by linarith [width_lower hb (hd.trans hle)]
    field_simp
    all_goals ring]
  change _ ≤ a.price b Z + D * _
  rw [show (D-D')/2 = a.base - (schedule hb hd).base by
    change _ = D/2 - D'/2
    ring]
  have ha : 2*a.base = D := by change 2 * (D/2) = D; ring
  rw [ha] at hk
  exact le_trans (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hh)) _) _) hk

end Schedule
end Budget
section Sharpness

abbrev Cube (d N : ℕ) := Torus (fun _ : Fin (d+1) => N)

private def pair (d N a : ℕ) : Finset (Cube d N) :=
  {0, fun _ => (a : ZMod N)}

variable {N a : ℕ}

private theorem pair_close (d : ℕ) (ha : r < a) (hn : 2*a ≤ N) (hs : a ≤ s) :
    (pair d N a).card = 2 ∧ Apart r (pair d N a) ∧
      (crowded s (pair d N a)).card = 2 := by
  let v : Cube d N := fun _ => (a : ZMod N)
  have he : v ∉ box r 0 := by
    intro h
    obtain ⟨k,hk,hv⟩ := mem_box.mp h
    have hu : ((a : ℤ) : ZMod N) = (k 0 : ZMod N) := by
      simpa only [v, Pi.zero_apply, zero_add, Int.cast_natCast] using hv 0
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hu.symm
    have ht := abs_le.mp (hk 0)
    have h₀ : 0 < (a : ℤ) - k 0 := by omega
    have := Int.le_of_dvd h₀ hd
    omega
  have hn' : 0 ≠ v := fun h => he (h ▸ center r 0)
  have hv : v ∈ box s 0 :=
    mem_box.mpr ⟨fun _ => (a : ℤ), fun _ => by simpa, by simp [v]⟩
  have hc : (pair d N a).card = 2 := card_pair hn'
  refine ⟨hc, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [pair,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · rfl
    · exact (he hxy).elim
    · exact (he (symm hxy)).elim
    · rfl
  · suffices hh : crowded s (pair d N a) = pair d N a by rw [hh,hc]
    apply filter_eq_self.mpr
    intro x hx
    simp only [pair,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact ⟨v,mem_insert_of_mem (mem_singleton_self v),hn',hv⟩
    · exact ⟨0,mem_insert_self _ _,hn'.symm,symm hv⟩

private theorem pair_project (d : ℕ) (hn : 2*a ≤ N) (ha : 0 < a) :
    (pair d (b*N) (b*a)).image (cell (0 : Cube d (b*N))) = pair d N a := by
  have h : b*a < b*N := Nat.mul_lt_mul_of_pos_left (by omega) (NeZero.pos _)
  have he : cell (0 : Cube d (b*N)) (fun _ => (↑(b*a) : ZMod (b*N))) =
      fun _ => (a : ZMod N) := by
    funext i
    simp only [cell, Pi.zero_apply, add_zero, cellCoord,
      ZMod.val_natCast_of_lt h, Nat.mul_div_cancel_left _ (NeZero.pos b)]
  have hz : cell (0 : Cube d (b*N)) 0 = 0 := by
    funext i
    simp [cell,cellCoord]
  simp only [pair, image_insert, image_singleton, he, hz]

/-- An obstruction for any time-dependent charge taking values between
D and 2D on pairs. Along H genuine projections of a pair, a uniform
credit c for each crowded site has to satisfy 2 H c ≤ D. -/
theorem pair_limit (d H : ℕ) (ha : r < a) (hn : 2*a ≤ N) (hs : b^H*a ≤ s)
    (F : ℕ → (m : ℕ) → Finset (Cube d m) → ℝ) {D c : ℝ}
    (value : ∀ i ≤ H, ∀ m ≥ N, ∀ Z, Z.card = 2 → D ≤ F i m Z ∧ F i m Z ≤ 2*D)
    (gain : ∀ i < H, ∀ m ≥ N, ∀ Z : Finset (Cube d (b*m)),
      let Y := Z.image (cell (0 : Cube d (b*m)))
      Z.card = 2 → Y.card = 2 → Apart r Y →
        F i m Y + c * (crowded s Z).card ≤ F (i+1) (b*m) Z) :
    2 * H * c ≤ D := by
  have hb := NeZero.pos b
  have hi (i : ℕ) : 0 < b^i := by positivity
  have hm (i : ℕ) : N ≤ b^i*N := Nat.le_mul_of_pos_left _ (hi _)
  have hl (i : ℕ) : r < b^i*a := lt_of_lt_of_le ha (Nat.le_mul_of_pos_left _ (hi _))
  have hk (i : ℕ) : 2*(b^i*a) ≤ b^i*N := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ hn
  have hh (i : ℕ) (e : i ≤ H) : b^i*a ≤ s :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb e)).trans hs
  have hw (i : ℕ) (h : i ≤ H) :
      D + 2*i*c ≤ F i (b^i*N) (pair d (b^i*N) (b^i*a)) := by
    induction i with
    | zero =>
      simpa using (value 0 (Nat.zero_le _) _ (hm 0) _ (pair_close d (hl 0) (hk 0)
        (hh 0 (Nat.zero_le _))).1).1
    | succ i ih =>
      have h₁ := pair_close d (hl i) (hk i) (hh i (by omega))
      have h₂ := pair_close d (hl (i+1)) (hk (i+1)) (hh (i+1) h)
      rw [pow_succ', mul_assoc b (b^i) N, mul_assoc b (b^i) a] at h₂ ⊢
      have hh' := gain i h _ (hm i) (pair d (b*(b^i*N)) (b*(b^i*a)))
      dsimp only at hh'
      rw [pair_project _ (hk i) (lt_of_le_of_lt (Nat.zero_le _) (hl i))] at hh'
      have hg := hh' h₂.1 h₁.1 h₁.2.1
      rw [h₂.2.2] at hg
      push_cast at hg ⊢
      linarith only [ih (by omega),hg]
  have hv := (value H le_rfl _ (hm H) _ (pair_close d (hl H) (hk H) hs).1).2
  linarith only [hw H le_rfl,hv]

end Sharpness
end Packing
end Mettapedia.Combinatorics.PolymerGas.CoverBox
