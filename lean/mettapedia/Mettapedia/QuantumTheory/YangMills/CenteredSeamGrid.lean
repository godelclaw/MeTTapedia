import Mettapedia.QuantumTheory.YangMills.CenteredCopyScale
import Mettapedia.QuantumTheory.YangMills.CenteredSeamCircuit

/-!
# Planes through all the seams in a chosen pair of directions

Allocate the first two coordinates to the squares and the other
two to their transverse translates. The resulting grids partition
all fine sites even on tori with a period of one.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Seam

open CenteredConnectors CenteredWords CenteredTileBound CellGauge CellGauge.Tube
open SU2WilsonBlockPilot (SU2)

abbrev Width (k m : ℕ) := Fin (2*half k m + 1)

def offsets (r u v p q : ℕ) : Site :=
  ![(p:ℤ), (q:ℤ), (u:ℤ)-r, (v:ℤ)-r]

def sheet (k m : ℕ) {n : Axis → ℕ} (x : Box n) (u v p q : ℕ) :=
  atOffset k m n (fun i => (x i).val) (offsets (half k m) u v p q)

variable {n : Axis → ℕ} {k m : ℕ}

theorem right_step (x : Box n) (u v p q : ℕ) :
    sheet k m x u v (p+1) q = sheet k m x u v p q + unit (grid k n m) 0 := by
  have hh : offsets (half k m) u v (p+1) q = offsets (half k m) u v p q + basis 0 := by
    funext j
    fin_cases j <;> simp [offsets,basis]
  rw [sheet,hh,offset_next,sheet]

theorem up_step (x : Box n) (u v p q : ℕ) :
    sheet k m x u v p (q+1) = sheet k m x u v p q + unit (grid k n m) 1 := by
  have hh : offsets (half k m) u v p (q+1) = offsets (half k m) u v p q + basis 1 := by
    funext j
    fin_cases j <;> simp [offsets,basis]
  rw [sheet,hh,offset_next,sheet]

variable [∀ i, NeZero (n i)]

private theorem digit {j : Axis} {x y : ZMod (n j)} {p q : Width k m} (r : ℤ)
    (h : (((((2*k+1)^m:ℕ):ℤ)*x.val + (p.val-r) : ℤ) : ZMod (grid k n m j)) =
         (((((2*k+1)^m:ℕ):ℤ)*y.val + (q.val-r) : ℤ) : ZMod (grid k n m j))) :
    x = y ∧ p = q := by
  have hh : (((2*k+1)^m*x.val+p.val:ℕ) : ZMod (grid k n m j)) =
      (((2*k+1)^m*y.val+q.val:ℕ) : ZMod (grid k n m j)) := by
    rw [← add_sub_assoc,← add_sub_assoc] at h
    push_cast at *
    exact sub_left_inj.mp h
  have ha := side k m
  have hb (s : ZMod (n j)) (t : Width k m) :
      (2*k+1)^m*s.val + t.val < grid k n m j := by
    rw [grid_size]
    have := Nat.mul_le_mul_left ((2*k+1)^m) (show s.val+1 ≤ n j from s.val_lt)
    rw [Nat.mul_add,mul_one] at this
    omega
  have hv := congrArg ZMod.val hh
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (hb x p),
    Nat.mod_eq_of_lt (hb y q)] at hv
  have hu : p.val < (2*k+1)^m := by omega
  have hw : q.val < (2*k+1)^m := by omega
  have ht := congrArg (· % (2*k+1)^m) hv
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hw] at ht
  have hx : x.val = y.val := by
    rw [ht] at hv
    exact Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_right_cancel hv)
  exact ⟨ZMod.val_injective _ hx,Fin.ext ht⟩

abbrev Index (k m : ℕ) (n : Axis → ℕ) :=
  Box n × Width k m × Width k m × Width k m × Width k m

def locate (k m : ℕ) (n : Axis → ℕ) (z : Index k m n) : Box (grid k n m) :=
  sheet k m z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2

theorem locate_inj (k m : ℕ) (n : Axis → ℕ) [∀ i, NeZero (n i)] :
    Function.Injective (locate k m n) := by
  rintro ⟨x,u,v,p,q⟩ ⟨y,u',v',p',q'⟩ h
  have he (j : Axis) := congrFun h j
  simp only [locate,sheet,atOffset,project,Pi.add_apply,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply] at he
  have h0 := digit (k := k) (m := m) (x := x 0) (y := y 0) (p := p) (q := p') 0
    (by rw [sub_zero,sub_zero]; exact he 0)
  have h1 := digit (k := k) (m := m) (x := x 1) (y := y 1) (p := q) (q := q') 0
    (by rw [sub_zero,sub_zero]; exact he 1)
  have h2 := digit (k := k) (m := m) (x := x 2) (y := y 2) (p := u) (q := u') (half k m)
    (he 2)
  have h3 := digit (k := k) (m := m) (x := x 3) (y := y 3) (p := v) (q := v') (half k m)
    (he 3)
  have he : x = y := by
    funext j
    fin_cases j
    · exact h0.1
    · exact h1.1
    · exact h2.1
    · exact h3.1
  rw [he,h0.2,h1.2,h2.2,h3.2]

theorem sheets (k m : ℕ) (f : Box (grid k n m) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x : Box n, ∑ u : Width k m, ∑ v : Width k m,
      ∑ p ∈ range (2*half k m + 1), ∑ q ∈ range (2*half k m + 1), f (sheet k m x u v p q))
        ≤ ∑ y, f y := by
  let L := locate k m n
  have h : ∑ t : Index k m n, f (L t) ≤ ∑ y, f y := by
    rw [← sum_image (f := f) (g := L) (locate_inj k m n).injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hf y)
  simp_rw [← Fin.sum_univ_eq_sum_range]
  simpa only [Index,Fintype.sum_prod_type] using! h

private theorem halo {r u v p q : ℕ} (hu : u < 2*r+1) (hv : v < 2*r+1)
    (hp : p < 2*r+1) (hq : q < 2*r+1) :
    ∀ j, -(r:ℤ) ≤ offsets r u v p q j ∧ offsets r u v p q j ≤ 2*(r:ℤ) := by
  intro j
  fin_cases j <;> simp [offsets] <;> omega

private theorem corner (x : Box n) {r u v p q : ℕ} (hu : u < 2*r+1) (hv : v < 2*r+1) :
    project n ((fun i => ((x i).val:ℤ)) + carry r (offsets r u v p q)) =
      x + (if r < p then unit n 0 else 0) + (if r < q then unit n 1 else 0) := by
  have hc : carry r (offsets r u v p q) =
      (if r < p then basis 0 else 0) + (if r < q then basis 1 else 0) := by
    funext j
    by_cases hp : r < p <;> by_cases hq : r < q <;>
      fin_cases j <;> simp [carry,offsets,basis,hp,hq] <;> omega
  rw [hc]
  funext j
  simp only [project,Pi.add_apply,Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val]
  split_ifs <;> fin_cases j <;> simp [basis,unit]

theorem horizontal (k m : ℕ) (V : Field (Box n) SU2) (x : Box n)
    (u v : Width k m) {p q : ℕ} (hp : p < 2*half k m+1) (hq : q < 2*half k m+1) :
    copies k V m (sheet k m x u v p q,0) =
      if p = half k m then (if q ≤ half k m then V (x,0) else V (x+unit n 1,0)) else 1 := by
  rw [sheet,copies_halo V _ _ _ (halo u.isLt v.isLt hp hq),corner x u.isLt v.isLt]
  by_cases hh : p = half k m
  · subst p
    by_cases h : q ≤ half k m
    · simp [offsets,h,not_lt.mpr h]
    · simp [offsets,h,lt_of_not_ge h]
  · simp [offsets,hh]

theorem vertical (k m : ℕ) (V : Field (Box n) SU2) (x : Box n)
    (u v : Width k m) {p q : ℕ} (hp : p < 2*half k m+1) (hq : q < 2*half k m+1) :
    copies k V m (sheet k m x u v p q,1) =
      if q = half k m then (if p ≤ half k m then V (x,1) else V (x+unit n 0,1)) else 1 := by
  rw [sheet,copies_halo V _ _ _ (halo u.isLt v.isLt hp hq),corner x u.isLt v.isLt]
  by_cases hh : q = half k m
  · subst q
    by_cases h : p ≤ half k m
    · simp [offsets,h,not_lt.mpr h]
    · simp [offsets,h,lt_of_not_ge h]
  · simp [offsets,hh]

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Seam
