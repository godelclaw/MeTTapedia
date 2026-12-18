import Mettapedia.Combinatorics.PolymerGas.CoverScale
import Mathlib.Data.ZMod.Basic

/-!
# Connected box covers on rectangular tori

Use image sets of integer offsets throughout, so short periods and
winding across seams need no exceptional cases. A blocked site can be
enlarged by an entire coarse box before measuring its support.
-/

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Mettapedia.Combinatorics.PolymerGas.CoverBox

variable {d : ℕ} {n : Fin d → ℕ}

abbrev Torus (n : Fin d → ℕ) := ∀ i, ZMod (n i)

/-- Closed sup box of integer radius, with periodic identification. -/
def box (r : ℕ) (x : Torus n) : Finset (Torus n) :=
  (Fintype.piFinset (fun _ : Fin d => Icc (-(r : ℤ)) (r : ℤ))).image fun k i =>
    x i + (k i : ZMod (n i))

variable {r s : ℕ} {x y z : Torus n}

theorem mem_box : y ∈ box r x ↔
    ∃ k : Fin d → ℤ, (∀ i, |k i| ≤ r) ∧ ∀ i, y i = x i + (k i : ZMod (n i)) := by
  simp only [box, mem_image, Fintype.mem_piFinset, mem_Icc, abs_le]
  exact ⟨fun ⟨k, h, h'⟩ => ⟨k, h, congrFun h'.symm⟩,
    fun ⟨k, h, h'⟩ => ⟨k, h, (funext h').symm⟩⟩

@[simp] theorem center (r : ℕ) (x : Torus n) : x ∈ box r x :=
  mem_box.mpr ⟨0, by simp, by simp⟩

theorem mono (h : r ≤ s) (x : Torus n) : box r x ⊆ box s x := by
  intro y hy
  obtain ⟨k, hk, he⟩ := mem_box.mp hy
  exact mem_box.mpr ⟨k, fun i => (hk i).trans (by exact_mod_cast h), he⟩

theorem symm (h : y ∈ box r x) : x ∈ box r y := by
  obtain ⟨k, hk, he⟩ := mem_box.mp h
  exact mem_box.mpr ⟨-k, fun i => by simpa using hk i,
    fun i => by rw [he]; simp⟩

theorem add (h : y ∈ box r x) (h' : z ∈ box s y) : z ∈ box (r + s) x := by
  obtain ⟨k, hk, he⟩ := mem_box.mp h
  obtain ⟨l, hl, hf⟩ := mem_box.mp h'
  refine mem_box.mpr ⟨k + l, fun i => ?_, fun i => by simp [hf, he, add_assoc]⟩
  rw [Pi.add_apply, Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (hk i) (hl i))

theorem card (r : ℕ) (x : Torus n) : (box r x).card ≤ (2 * r + 1)^d := by
  apply card_image_le.trans
  rw [Fintype.card_piFinset]
  have h : (Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by rw [Int.card_Icc]; omega
  simp [h]

private def corner (s : ℕ) (x : Torus n) (ε : Fin d → Bool) : Torus n :=
  fun i => x i + ((if ε i then (s : ℤ) else -(s : ℤ)) : ℤ)

private theorem half_cover (s : ℕ) (x : Torus n) :
    box (2 * s) x ⊆ univ.biUnion (fun ε => box s (corner s x ε)) := by
  intro y hy
  obtain ⟨k, hk, he⟩ := mem_box.mp hy
  let ε := fun i => decide (0 ≤ k i)
  refine mem_biUnion.mpr ⟨ε, mem_univ _, mem_box.mpr
    ⟨fun i => k i - (if ε i then (s : ℤ) else -(s : ℤ)), ?_, ?_⟩⟩
  · intro i
    have := abs_le.mp (hk i)
    simp only [ε, decide_eq_true_eq, abs_le]
    split <;> omega
  · intro i
    rw [corner, he, Int.cast_sub]
    abel

private theorem corner_common (s : ℕ) (x : Torus n) (ε : Fin d → Bool) :
    x ∈ box s (corner s x ε) := by
  apply symm
  exact mem_box.mpr ⟨fun i => if ε i then (s : ℤ) else -s,
    fun i => by cases h : ε i <;> simp [h], fun _ => rfl⟩

variable [∀ i, NeZero (n i)]

theorem doubling_cover (r k : ℕ) (x : Torus n) :
    ∃ U ∈ connectedPlaquettes (box r : Torus n → Finset _),
      box (2^k * r) x ⊆ U.biUnion (box r) ∧ U.card ≤ (2^d)^k := by
  induction k generalizing x with
  | zero =>
    refine ⟨{x}, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp, by simp⟩
    rw [coe_singleton]
    exact SimpleGraph.Connected.of_subsingleton
  | succ k ih =>
    let s := 2^k * r
    obtain ⟨U, hu, hs, hc⟩ := join_covers (box r)
      (fun ε => box s (corner s x ε)) univ_nonempty
      (fun ε _ => corner_common s x ε) (fun ε _ => ih (corner s x ε))
    refine ⟨U, hu, ?_, ?_⟩
    · rw [pow_succ', mul_assoc]
      exact (half_cover s x).trans hs
    · simpa only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        pow_succ' (2^d) k] using hc

theorem covers (hr : 0 < r) : CoversAll (box r : Torus n → Finset _) := by
  let k := univ.sup n
  obtain ⟨U, hu, hs, -⟩ := doubling_cover r k (0 : Torus n)
  refine ⟨U, hu, fun x => hs (mem_box.mpr ⟨fun i => ((x i).val : ℤ), ?_, ?_⟩)⟩
  · intro i
    rw [Int.abs_natCast]
    have hi : n i ≤ k := le_sup (f := n) (mem_univ i)
    exact_mod_cast (ZMod.val_lt (x i)).le.trans (hi.trans
      ((Nat.lt_two_pow_self (n := k)).le.trans (Nat.le_mul_of_pos_right _ hr)))
  · intro i
    simp

theorem volume (hr : 0 < r) (S : Finset (Torus n)) :
    S.card ≤ coverSize (box r) S * (2 * r + 1)^d :=
  (covers hr).card_le (card r) S

variable {b : ℕ} [NeZero b]

/-- Divide a periodic coordinate after choosing its canonical representative. -/
def cellCoord {m : ℕ} (b : ℕ) (u : ZMod (b*m)) : ZMod m :=
  ((u.val / b : ℕ) : ZMod m)

theorem cellCoord_cast {m : ℕ} [NeZero m] (z : ℤ) :
    cellCoord b (z : ZMod (b*m)) = ((z / b : ℤ) : ZMod m) := by
  let v := (z : ZMod (b*m)).val
  have he : ((v : ℤ) : ZMod (b*m)) = (z : ZMod (b*m)) := by
    simp [v]
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  have hb : (b : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne b
  have hh : z = v + (b : ℤ) * (m * k) := by
    rw [Nat.cast_mul, mul_assoc] at hk
    exact (sub_eq_iff_eq_add'.mp hk)
  change ((v / b : ℕ) : ZMod m) = _
  rw [hh, Int.add_mul_ediv_left _ _ hb, Int.cast_add, Int.cast_mul]
  simp [← Int.natCast_ediv]

private theorem cellCoord_step {m : ℕ} [NeZero m] (u : ZMod (b*m))
    (k : ℤ) (hk : |k| ≤ (b : ℤ) * r) :
    ∃ l : ℤ, |l| ≤ r ∧ cellCoord b (u + (k : ZMod (b*m))) = cellCoord b u + (l : ZMod m) := by
  let a := (u.val : ℤ)
  have he : (a : ZMod (b*m)) = u := by simp [a]
  have hb : 0 < (b : ℤ) := by exact_mod_cast NeZero.pos b
  refine ⟨(a+k) / b - a / b, ?_, ?_⟩
  · have hlo := Int.emod_nonneg a hb.ne'
    have hhi := Int.emod_lt_of_pos a hb
    have hu := Int.emod_add_mul_ediv a b
    have h := abs_le.mp hk
    have hl : a / b - r ≤ (a + k) / b := by
      rw [Int.le_ediv_iff_mul_le hb]
      nlinarith
    have hr : (a + k) / b < a / b + r + 1 := by
      rw [Int.ediv_lt_iff_lt_mul hb]
      nlinarith
    rw [abs_le]
    omega
  · rw [← he, ← Int.cast_add, cellCoord_cast, cellCoord_cast, Int.cast_sub]
    abel

abbrev Fine (b : ℕ) (n : Fin d → ℕ) := Torus (fun i => b * n i)

/-- Any common translation may be used for the block origin. -/
def cell (a x : Fine b n) : Torus n :=
  fun i => cellCoord b (x i + a i)

theorem cell_box (a : Fine b n) {x y : Fine b n} (h : y ∈ box (b * r) x) :
    cell a y ∈ box r (cell a x) := by
  obtain ⟨k, hk, he⟩ := mem_box.mp h
  choose l hl hu using fun i => cellCoord_step (r := r) (x i + a i) (k i)
    (by simpa only [Nat.cast_mul] using hk i)
  refine mem_box.mpr ⟨l, hl, fun i => ?_⟩
  rw [cell, cell, he, add_right_comm, hu]

omit [∀ i, NeZero (n i)] in
private theorem walk_radius (p : (plaquetteGraph (box r)).Walk x y) :
    p.support.toFinset.biUnion (box r) ⊆ box ((2 * p.length + 1) * r) x := by
  induction p with
  | nil => simp
  | @cons x u y h p ih =>
    obtain ⟨v, hv, hv'⟩ := not_disjoint_iff.mp h.2
    have hu := add hv (symm hv')
    intro z hz
    obtain ⟨j, hj, hjz⟩ := mem_biUnion.mp hz
    rw [List.mem_toFinset, SimpleGraph.Walk.support_cons, List.mem_cons] at hj
    rw [SimpleGraph.Walk.length_cons]
    rcases hj with rfl|hj
    · exact mono (Nat.le_mul_of_pos_left _ (by omega)) _ hjz
    · have h' := ih (mem_biUnion.mpr ⟨j, List.mem_toFinset.mpr hj, hjz⟩)
      simpa only [show r + r + (2 * p.length + 1) * r =
        (2 * (p.length + 1) + 1) * r by ring] using add hu h'

/-- The factor on the right depends on the ratio of the radii and
the enlargement, independently of the periods and the block side. -/
theorem projection (a : Fine b n) (hr : 0 < r) (hs : 0 < s)
    {t k : ℕ} (ht : 3 * r + t ≤ 2^k * s) (S : Finset (Fine b n)) :
    b * coverSize (box s) (S.biUnion (fun x => box t (cell a x))) ≤
      (b + 2 * (coverSize (box r) S - 1)) * (2^d)^k := by
  apply (covers hs).rescale (covers hr) _ _ (NeZero.pos b) _ S
  · intro x
    exact ⟨cell a x, mem_biUnion.mpr ⟨x, center _ _, center _ _⟩⟩
  · intro i j p hp
    obtain ⟨U, hu, hi, hc⟩ := doubling_cover s k (cell a i)
    refine (coverSize_le _ hu ?_).trans hc
    intro z hz
    obtain ⟨u, hpu, hu⟩ := mem_biUnion.mp hz
    obtain ⟨v, hv, hz⟩ := mem_biUnion.mp hu
    have hb := NeZero.pos b
    have hh : (2 * p.length + 1) * r ≤ b * (3 * r) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have hv' := mono hh i (walk_radius p (mem_biUnion.mpr ⟨u, hpu, hv⟩))
    exact hi (mono ht _ (add (cell_box a hv') hz))

def residue (a y : Fine b n) : Fin d → Fin b := fun i =>
  ⟨(y i + a i).val % b, Nat.mod_lt _ (NeZero.pos _)⟩

private lemma cellCoord_val {m : ℕ} [NeZero m] (u : ZMod (b*m)) :
    (cellCoord b u).val = u.val / b := by
  apply ZMod.val_natCast_of_lt
  rw [Nat.div_lt_iff_lt_mul (NeZero.pos _), Nat.mul_comm m b]
  exact ZMod.val_lt u

theorem cell_residue_injective (a : Fine b n) :
    Function.Injective (fun y => (cell a y, residue a y)) := by
  intro y z h
  have hh : cell a y = cell a z := congrArg Prod.fst h
  have hr : residue a y = residue a z := congrArg Prod.snd h
  funext i
  have hv := congrArg ZMod.val (congrFun hh i)
  simp only [cell, cellCoord_val] at hv
  have hw : (y i + a i).val % b = (z i + a i).val % b :=
    congrArg Fin.val (congrFun hr i)
  apply add_right_cancel (b := a i)
  apply ZMod.val_injective
  calc
    _ = _ := (Nat.mod_add_div (y i + a i).val b).symm
    _ = _ := by rw [hv, hw, Nat.mod_add_div]

/-- Pulling a site test back through both the block and the extra
neighborhood costs at most this many fine sites. -/
theorem incidence (a : Fine b n) (x : Torus n) (t : ℕ) :
    (univ.filter fun y => x ∈ box t (cell a y)).card ≤ (2*t+1)^d * b^d := by
  let f := fun y => (cell a y, residue a y)
  have he : (univ.filter (fun y => x ∈ box t (cell a y))).image f ⊆ box t x ×ˢ univ := by
    intro u hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
    exact mem_product.mpr ⟨symm (mem_filter.mp hy).2, mem_univ _⟩
  have h := card_le_card he
  rw [card_image_of_injective _ (cell_residue_injective a), card_product, card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right _ (card t x))

/-- If each short part of a tour meets at most one distinguished site,
many sites force a large connected cover. -/
theorem separated_count (hr : 0 < r) {l : ℕ} (hl : 0 < l)
    {Z S : Finset (Torus n)} (hz : Z ⊆ S)
    (hsep : ∀ x ∈ Z, ∀ y ∈ Z, y ∈ box (2 * ((2*l+1)*r)) x → x = y) :
    l * Z.card ≤ l + 2 * (coverSize (box r) S - 1) := by
  let cost := fun T : Finset (Torus n) => (T ∩ Z).card
  have hu (U V) (_ : ¬Disjoint U V) : cost (U ∪ V) ≤ cost U + cost V := by
    unfold cost
    rw [union_inter_distrib_right]
    exact card_union_le _ _
  have hn (i : Torus n) : (box r i).Nonempty := ⟨i, center _ _⟩
  have hshort {i j : Torus n} (p : (plaquetteGraph (box r)).Walk i j) (hp : p.length ≤ l) :
      cost (p.support.toFinset.biUnion (box r)) ≤ 1 := by
    have h := (walk_radius p).trans (mono (Nat.mul_le_mul_right r
      (show 2*p.length+1 ≤ 2*l+1 by omega)) i)
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx, hxz⟩ := mem_inter.mp hx
    obtain ⟨hy, hyz⟩ := mem_inter.mp hy
    apply hsep x hxz y hyz
    rw [two_mul]
    exact add (symm (h hx)) (h hy)
  obtain ⟨i, p, hh, hp⟩ := (covers hr).tour S
  have hc := CoversAll.walk_cost cost hu hn hl hshort p
  unfold cost at hc
  rw [inter_eq_right.mpr (hz.trans hh), mul_one] at hc
  exact hc.trans (Nat.add_le_add_left hp l)

/-- For at least two separated sites the estimate gives a separate
exponential allowance per site from the original support cost. -/
theorem separated_price (hr : 0 < r) {l : ℕ} (hl : 0 < l)
    {Z S : Finset (Torus n)} (hz : Z ⊆ S) (hc : 2 ≤ Z.card)
    (hsep : ∀ x ∈ Z, ∀ y ∈ Z, y ∈ box (2 * ((2*l+1)*r)) x → x = y)
    {a : ℝ} (ha : 0 ≤ a) :
    Real.exp (a * l / 4) ^ Z.card ≤ Real.exp (a * coverSize (box r) S) := by
  have h := separated_count hr hl hz hsep
  have hh : l * Z.card ≤ 4 * coverSize (box r) S := by
    have := Nat.mul_le_mul_left l hc
    omega
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hh' : (l : ℝ) * Z.card ≤ 4 * coverSize (box r) S := by exact_mod_cast hh
  linarith [mul_le_mul_of_nonneg_left hh' ha]

/-- A fixed free allowance for short covers absorbs the additive projection
cost. The excess over that allowance halves on each projection. -/
theorem excess (a : Fine b n) (hr : 0 < r) (hs : 0 < s)
    {t k : ℕ} (ht : 3 * r + t ≤ 2^k * s) (hb : 4 * (2^d)^k ≤ b)
    (S : Finset (Fine b n)) :
    2 * (coverSize (box s) (S.biUnion (fun x => box t (cell a x))) - 2 * (2^d)^k) ≤
      coverSize (box r) S - 2 * (2^d)^k := by
  let u := coverSize (box s) (S.biUnion (fun x => box t (cell a x)))
  let v := coverSize (box r) S
  let m := (2^d)^k
  have h : b*u ≤ (b + 2*(v-1))*m := projection a hr hs ht S
  have h' : 2*u ≤ 2*m + (v-1) := by
    apply Nat.le_of_mul_le_mul_left _ (NeZero.pos b)
    calc
      _ = 2 * (b*u) := by ring
      _ ≤ 2 * ((b + 2*(v-1))*m) := Nat.mul_le_mul_left _ h
      _ = b * (2*m) + (4*m)*(v-1) := by ring
      _ ≤ b * (2*m) + b*(v-1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _
      _ = _ := by ring
  change 2 * (u - 2*m) ≤ v - 2*m
  omega

end Mettapedia.Combinatorics.PolymerGas.CoverBox
