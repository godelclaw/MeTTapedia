import Mettapedia.Combinatorics.WitnessRigidity.PivotSlices
import Mettapedia.Combinatorics.WitnessRigidity.Endpoint

/-!
# Accounting for an isotropic affine reading

One zero per cell is forced by the vanishing self pairing.
Where an orthogonal second reading has a nonzero self pairing,
two active points cannot exhaust the remaining places.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Filtration

open Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x : Finset ι} {i : ι} {b : Bool} {m r : ℕ}
  {U V : Submodule F (Finset ι → F)} {S : Finset (Finset ι)}

/-- A nonzero centered direction of specified vanishing order. -/
structure Direction (f : Finset ι → F) (Y : Finset ι) (g : Finset ι → F)
    (m : ℕ) : Prop extends Centered f Y g where
  live : Live f g
  depth : Vanishes (f*g) m

omit [Fintype ι] [DecidableEq ι] in
theorem live_iff : Live f g ↔ f*g ≠ 0 := by
  constructor
  · rintro ⟨x,hx,ne⟩ e
    exact mul_ne_zero hx ne (congrFun e x)
  intro ne
  by_contra hn
  apply ne
  funext x
  by_cases hx : f x = 0
  · simp [hx]
  simp [not_live hn hx]

theorem Direction.minimum (a : Direction f Y g m) :
    2^m ≤ weight (f*g) := by
  obtain ⟨x,hx,nz⟩ := a.live
  exact a.depth.minimum (weight_pos.mpr ⟨x,mul_ne_zero hx nz⟩)

theorem subset_cell (f g : Finset ι → F) (Y y : Finset ι) :
    cell (f*g) Y y ⊆ cell f Y y := by
  intro x hx
  obtain ⟨nz,e⟩ := mem_cell.mp hx
  exact mem_cell.mpr ⟨left_ne_zero_of_mul nz,e⟩

theorem spare (p : Pivot f Y) (hy : y ⊆ Y)
    (z : pairing f Y g g y = 0) : (cell (f*g) Y y).card < (cell f Y y).card := by
  have sub := subset_cell f g Y y
  by_contra! h
  have eq := eq_of_subset_of_card_le sub h
  have one (x) (hx : x ∈ cell f Y y) : g x * g x = 1 := by
    rw [← eq] at hx
    exact (show ∀ a : F, a ≠ 0 → a*a=1 by decide) _
      (right_ne_zero_of_mul (mem_cell.mp hx).1)
  rw [pairing_sum,sum_congr rfl (g := f) (fun x hx => by rw [one x hx,mul_one]),
    ← face_eq_sum] at z
  exact p.face_ne hy z

theorem fewer (p : Pivot f Y) (z : pairing f Y g g = 0) :
    weight (f*g) + 2^Y.card ≤ weight f := by
  have e := sum_le_sum (s := Y.powerset) fun y hy =>
    Nat.succ_le_of_lt (spare p (mem_powerset.mp hy) (g := g) (congrFun z y))
  simp only [Nat.succ_eq_add_one,sum_add_distrib,sum_cell_card,sum_const,
    smul_eq_mul,mul_one,card_powerset] at e
  exact e

theorem orthogonal_three (a : Centered f Y g) (d : Centered f Y h) (hy : y ⊆ Y)
    (sg : pairing f Y g g y = 0) (mix : pairing f Y g h y = 0)
    (two : (cell (f*g) Y y).card = 2) (three : (cell f Y y).card = 3) :
    pairing f Y h h y = 0 := by
  obtain ⟨x,z,ne,e⟩ := card_eq_two.mp two
  have ss := subset_cell f g Y y
  have card : (cell f Y y \ cell (f*g) Y y).card = 1 := by
    rw [card_sdiff_of_subset ss,three,two]
  obtain ⟨t,kt⟩ := card_eq_one.mp card
  have tm := mem_sdiff.mp (show t ∈ cell f Y y \ cell (f*g) Y y by simp [kt])
  have ht := (mem_cell.mp tm.1).1
  have tne : t ∉ ({x,z} : Finset (Finset ι)) := e ▸ tm.2
  have shape : cell f Y y = insert t {x,z} := by
    rw [← e,← singleton_union,← kt,sdiff_union_of_subset ss]
  have zf : (f*g) z ≠ 0 := (mem_cell.mp (show z ∈ cell (f*g) Y y by simp [e])).1
  have mass : face (f*g) Y y = 0 := a.zero y hy
  rw [face_eq_sum,e,sum_pair ne] at mass
  have rel (l : Finset ι → F) (p : pairing f Y g l y = 0) : l z = l x := by
    change face (fun c => (f*g) c * l c) Y y = 0 at p
    rw [face_mul,e,sum_pair ne,eq_neg_of_add_eq_zero_left mass,neg_mul,
      neg_add_eq_zero] at p
    exact (mul_left_cancel₀ zf p).symm
  have gz := rel g sg
  have hz := rel h mix
  have gs : g x ≠ 0 := gz ▸ (right_ne_zero_of_mul zf)
  simp only [Pi.mul_apply,gz,← add_mul] at mass
  have mf := (mul_eq_zero.mp mass).resolve_right gs
  have v := d.zero y hy
  rw [face_mul,shape,sum_insert tne,sum_pair ne,hz,← add_mul,mf,zero_mul,add_zero] at v
  have he := (mul_eq_zero.mp v).resolve_left ht
  rw [pairing_sum,shape,sum_insert tne,sum_pair ne,hz,← add_mul,mf,he]
  simp

theorem orthogonal_sum (p : Pivot f Y) (a : Centered f Y g) (d : Centered f Y h)
    (sg : pairing f Y g g = 0) (mix : pairing f Y g h = 0)
    (q : ℕ) (small : q ≤ 4) (good : q = 4 → ∀ y, (cell (f*g) Y y).card ≠ 3) :
    (q-1) * weight (f*g) + q * weight (pairing f Y h h) + q * 2^Y.card ≤ q * weight f := by
  have bound (y) (hy : y ∈ Y.powerset) :
      (q-1) * (cell (f*g) Y y).card +
      q * (if pairing f Y h h y ≠ 0 then 1 else 0 : ℕ) + q ≤ q * (cell f Y y).card := by
    have l := spare p (g := g) (mem_powerset.mp hy) (congrFun sg y)
    split
    · rename_i nz
      have n1 := mt (fun e => d.pairing_single (mem_powerset.mp hy) e h) nz
      have n2 := orthogonal_three a d (mem_powerset.mp hy) (congrFun sg y) (congrFun mix y)
      have n3 : q = 4 → (cell (f*g) Y y).card ≠ 3 := fun e => good e y
      have n4 : (cell (f*g) Y y).card ≠ 1 := by
        intro e
        obtain ⟨x,hx⟩ := card_eq_one.mp e
        have z : face (f*g) Y y = 0 := a.zero _ (mem_powerset.mp hy)
        rw [face_eq_sum,hx,sum_singleton] at z
        exact (mem_cell.mp (show x ∈ cell (f*g) Y y by simp [hx])).1 z
      have n5 : (cell (f*g) Y y).card = 2 → (cell f Y y).card ≠ 3 :=
        fun e e' => nz (n2 e e')
      interval_cases q <;> simp only [Nat.reduceSub] <;> omega
    · interval_cases q <;> simp only [Nat.reduceSub] <;> omega
  have u := sum_le_sum bound
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    sum_cell_card,sum_cell_card,sum_presence (pairing f Y h h) Y
      (fun _ he => face_zero_outside _ he),sum_const,card_powerset,smul_eq_mul,mul_comm _ q] at u
  exact u

/-- An isotropic direction of order m pays three quarters of its
minimum independently of the self-test of an orthogonal direction. -/
theorem orthogonal (p : Pivot f Y) (a : Direction f Y g m) (d : Centered f Y h)
    (sg : pairing f Y g g = 0) (mix : pairing f Y g h = 0) :
    3 * 2^m + 4 * weight (pairing f Y h h) + 4 * 2^Y.card ≤ 4 * weight f := by
  have := a.minimum
  rcases a.depth.gap with e|e|e
  · have : 0 < 2^m := by positivity
    omega
  · have := orthogonal_sum p a.toCentered d sg mix 4 (by decide)
      (fun _ => no_three a.depth e Y)
    omega
  have := orthogonal_sum p a.toCentered d sg mix 3 (by decide) (by simp)
  omega

end Filtration

end Mettapedia.Combinatorics.WitnessRigidity
