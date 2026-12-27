import Mettapedia.QuantumTheory.YangMills.CenteredTubeExtremal

/-!
# Balanced digits of a repeated centered copy

The repeated copy has the same links as the single copy at the
product scale. Integer coordinates permit several cells to be used in
one formula, even when some of their torus labels coincide.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge.Tube

open CenteredConnectors CenteredWords CenteredTileBound
open SU2WilsonBlockPilot (SU2)

def half (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => (2*k+1)*half k m + k

theorem side (k m : ℕ) : 2*half k m + 1 = (2*k+1)^m := by
  induction m with
  | zero => simp [half]
  | succ m ih => rw [half,pow_succ',← ih]; ring

theorem grid_size (k m : ℕ) (n : Axis → ℕ) (i : Axis) :
    grid k n m i = (2*k+1)^m * n i := by
  induction m with
  | zero => simp [grid]
  | succ m ih =>
    change (2*k+1)*grid k n m i = _
    rw [ih,pow_succ',mul_assoc]

def project (n : Axis → ℕ) (x : Site) : Box n := fun i => x i

private theorem digits {k r : ℕ} {u : ℤ}
    (hu : -((2*(k:ℤ)+1)*r+k) ≤ u ∧ u ≤ (2*(k:ℤ)+1)*r+k) :
    ∃ z t : ℤ, (- (r:ℤ) ≤ z ∧ z ≤ r) ∧ (-(k:ℤ) ≤ t ∧ t ≤ k) ∧
        u = (2*(k:ℤ)+1)*z+t ∧ (u = (2*(k:ℤ)+1)*r+k ↔ z = r ∧ t = k) := by
  let a := 2*(k:ℤ)+1
  let z := (u+k)/a
  let t := (u+k)%a - k
  have ha : 0 < a := by unfold a; omega
  have ht : -(k:ℤ) ≤ t ∧ t ≤ k := by
    have := Int.emod_nonneg (u+k) ha.ne'
    have h := Int.emod_lt_of_pos (u+k) ha
    unfold t a at *
    omega
  have he : u = a*z+t := by
    have hh := Int.emod_add_mul_ediv (u+k) a
    unfold z t
    linarith
  change -(a*r+k) ≤ u ∧ u ≤ a*r+k at hu
  have hz : -(r:ℤ) ≤ z ∧ z ≤ r := by
    constructor
    · by_contra! h
      have hh := mul_le_mul_of_nonneg_left (show z ≤ -(r:ℤ)-1 by omega) ha.le
      unfold a at *
      linarith
    · by_contra! h
      have hh := mul_le_mul_of_nonneg_left (show (r:ℤ)+1 ≤ z by omega) ha.le
      unfold a at *
      linarith
  refine ⟨z,t,hz,ht,he,?_⟩
  change u = a*r+k ↔ _
  constructor
  · intro hu'
    have h : a*z ≤ a*r := mul_le_mul_of_nonneg_left hz.2 ha.le
    exact ⟨mul_left_cancel₀ ha.ne' (by linarith : a*z = a*r), by linarith⟩
  · rintro ⟨h,h'⟩
    rwa [← h,← h']

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k m : ℕ}

theorem copies_at (W : Field (Box n) SU2) (x z : Site) (hz : z ∈ tile (half k m)) (i : Axis) :
    copies k W m (project (grid k n m) (((2*k+1)^m:ℕ) • x + z), i) =
      replica (half k m) W (project n x) z i := by
  induction m generalizing z with
  | zero =>
    have h0 : z = 0 := by
      funext j
      have := mem_tile.mp hz j
      simp [half] at this ⊢
      exact le_antisymm this.2 this.1
    subst z
    simp only [pow_zero,one_smul,add_zero,half,replica,Pi.zero_apply,Nat.cast_zero,ite_true]
    rfl
  | succ m ih =>
    have hh (j : Axis) : -((2*(k:ℤ)+1)*half k m+k) ≤ z j ∧
        z j ≤ (2*(k:ℤ)+1)*half k m+k := by
      simpa only [half,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
        using mem_tile.mp hz j
    choose w u hw hu hsum htop using fun j => digits (hh j)
    let y := ((2*k+1)^m:ℕ) • x + w
    have hp : project (dilate k (grid k n m)) (((2*k+1)^(m+1):ℕ) • x + z) =
        point k (grid k n m) (project (grid k n m) y) u := by
      funext j
      have hs (b : ℤ) : scale (2*k+1) (grid k n m j) b =
          ((2*k+1:ℕ) : ZMod ((2*k+1)*grid k n m j)) * b := by simp [scale]
      simp only [project,point,anchor,y,Pi.add_apply,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply,hs,hsum j,
        pow_succ' _ m]
      push_cast
      ring
    change copy k (copies k W m)
      (project (dilate k (grid k n m)) (((2*k+1)^(m+1):ℕ) • x + z), i) = _
    rw [hp,copy_point _ _ (mem_tile.mpr hu)]
    have hi : z i = half k (m+1) ↔ w i = half k m ∧ u i = k := by
      simpa only [half,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using htop i
    simp only [replica,y,ih w (mem_tile.mpr hw),hi]
    split_ifs <;> tauto

/-- The halo of the positive cube uses at most one carry per digit. -/
def carry (r : ℕ) (z : Site) : Site := fun i => if (r:ℤ) < z i then 1 else 0

def atOffset (k m : ℕ) (n : Axis → ℕ) (x z : Site) :=
  project (grid k n m) (((2*k+1)^m:ℕ) • x + z)

theorem copies_halo (W : Field (Box n) SU2) (x z : Site) (i : Axis)
    (hz : ∀ j, - (half k m:ℤ) ≤ z j ∧ z j ≤ 2*(half k m:ℤ)) :
    copies k W m (atOffset k m n x z,i) =
      if z i = half k m then W (project n (x + carry (half k m) z),i) else 1 := by
  let c := carry (half k m) z
  let t := z - (2*half k m+1) • c
  have ht (j : Axis) : -(half k m:ℤ) ≤ t j ∧ t j ≤ half k m := by
    have := hz j
    simp only [t,Pi.sub_apply,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply,c,carry]
    split <;> push_cast <;> omega
  have he : z i = half k m ↔ t i = half k m := by
    have := hz i
    simp only [t,Pi.sub_apply,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply,c,carry]
    split <;> push_cast <;> omega
  have hh : atOffset k m n x z = atOffset k m n (x + c) t := by
    unfold atOffset t
    rw [side,smul_add,add_assoc,add_sub_cancel]
  rw [hh,atOffset,copies_at W _ _ (mem_tile.mpr ht),replica]
  simp only [← he,c]

omit [∀ i, NeZero (n i)] in
theorem offset_next (k m : ℕ) (n : Axis → ℕ) (x z : Site) (i : Axis) :
    atOffset k m n x (z + basis i) = atOffset k m n x z + unit (grid k n m) i := by
  funext j
  by_cases hj : j = i <;> simp [atOffset,project,basis,unit,hj,add_assoc]

theorem offset_injective {x z u : Site} (h : atOffset k m n x z = atOffset k m n x u)
    (hu : ∀ j, |z j - u j| ≤ 2*(half k m:ℤ)) : z = u := by
  funext j
  have hh := congrFun h j
  simp only [atOffset,project,Pi.add_apply,Int.cast_add,add_right_inj] at hh
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hh
  have ht : 2*half k m + 1 ≤ grid k n m j := by
    rw [grid_size,side]
    exact Nat.le_mul_of_pos_right _ (NeZero.pos _)
  have := abs_le.mp (hu j)
  symm
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hh
  omega

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge.Tube
