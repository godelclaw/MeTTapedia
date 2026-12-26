import Mettapedia.QuantumTheory.YangMills.CenteredExterior

/-!
# Chord estimates inside a centered cell and across its seams

Fix the coordinate tree separately in each cell. Only plaquettes with
at least one direction internal to a cell are tested. This leaves every
plaquette carrying the curvature of an arbitrary copied field untested.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge

open CenteredConnectors CenteredWords CenteredTileBound
open SU2WilsonBlockPilot (SU2)

variable {n : Axis → ℕ} {k : ℕ}

theorem shift (z : Site) (i j : Axis) :
    (z + basis i) j = z j + if j = i then 1 else 0 := by
  by_cases h : j = i <;> simp [basis,h]

theorem in_tile {z : Site} (hz : z ∈ tile k) {j : Axis} (hj : z j < k) :
    z + basis j ∈ tile k := by
  apply mem_tile.mpr
  intro i
  rw [shift]
  by_cases h : i = j
  · subst i
    have := mem_tile.mp hz j
    rw [ite_eq_left rfl]
    omega
  · simpa [h] using mem_tile.mp hz i

/-- Eliminate active coordinates in descending order of rank. -/
theorem travel (r : Rank) (J : Axis → Prop) (P : Site → Prop)
    (F : Site → SU2) (u : SU2) {d : ℝ} (hd : 0 ≤ d)
    (stable : ∀ z j z', P z → J j → (∀ i, i ≠ j → z' i = z i) → P z')
    (start : ∀ z, z ∈ tile k → P z → (∀ j, J j → z j = 0) → F z = u)
    (step : ∀ z j, z ∈ tile k → P z → J j → z j < k →
      (∀ i, J i → r j < r i → z i = 0) → gap (F z) (F (z + basis j)) ≤ d)
    {z : Site} (hz : z ∈ tile k) (hp : P z) :
    gap (F z) u ≤ 4 * (k : ℝ) * d := by
  have hn (w : Site) : 0 ≤ shell w := sum_nonneg fun _ _ => abs_nonneg _
  have aux (m : ℕ) (w : Site) (hm : shell w ≤ m) (hw : w ∈ tile k) (ht : P w) :
      gap (F w) u ≤ m * d := by
    induction m using Nat.strong_induction_on generalizing w with
    | h m ih =>
      by_cases h : ∀ j, J j → w j = 0
      · rw [start w hw ht h]
        simpa [gap] using (show 0 ≤ (m : ℝ) * d by positivity)
      push Not at h
      let S : Finset Axis := univ.filter fun i => J i ∧ w i ≠ 0
      have hs : S.Nonempty := by
        obtain ⟨i,hi⟩ := h
        exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
      obtain ⟨j,hj,hmax⟩ := exists_max_image S r hs
      obtain ⟨hJ,hne⟩ := (mem_filter.mp hj).2
      have last (i : Axis) (hi : J i) (hji : r j < r i) : w i = 0 := by
        by_contra he
        exact hji.not_ge (hmax i (mem_filter.mpr ⟨mem_univ _,hi,he⟩))
      let v := Function.update w j (if 0 < w j then w j - 1 else w j + 1)
      have same (i) (hi : i ≠ j) : v i = w i := Function.update_of_ne hi _ _
      have vj : v j = if 0 < w j then w j - 1 else w j + 1 :=
        Function.update_self _ _ _
      have hjw := mem_tile.mp hw j
      have hv : v ∈ tile k := by
        refine mem_tile.mpr fun i => ?_
        by_cases hi : i = j
        · subst i
          rw [vj]
          split <;> omega
        · rw [same _ hi]
          exact mem_tile.mp hw i
      have ht' := stable w j v ht hJ same
      have small : shell v + 1 = shell w := by
        rw [shell,shell,← sum_erase_add _ _ (mem_univ j),
          ← sum_erase_add _ (fun i => |w i|) (mem_univ j)]
        rw [sum_congr (s₂ := univ.erase j) (g := fun i => |w i|) rfl
          (fun i hi => congrArg abs (same i (mem_erase.mp hi).1)), vj]
        split <;> simp only [abs_eq_max_neg] <;> omega
      have hgap : gap (F w) (F v) ≤ d := by
        by_cases ha : 0 < w j
        · have hvw : v + basis j = w := by
            funext i
            rw [shift]
            by_cases hi : i = j
            · subst i
              rw [vj, ite_eq_left ha, ite_eq_left rfl]
              omega
            · simp [hi,same i hi]
          rw [symm]
          have he := step v j hv ht' hJ (by rw [vj, ite_eq_left ha]; omega) (by
            intro i hi hji
            rw [same i (by rintro rfl; exact lt_irrefl _ hji), last i hi hji])
          rwa [hvw] at he
        · have hwv : w + basis j = v := by
            funext i
            rw [shift]
            by_cases hi : i = j
            · subst i
              rw [vj,ite_eq_right ha,ite_eq_left rfl]
            · simp [hi,same i hi]
          have he := step w j hw ht hJ (by omega) last
          rwa [hwv] at he
      have h0 := hn v
      have he := ih (m-1) (by omega) v (by omega) hv ht'
      refine (triangle _ (F v) _).trans ((add_le_add hgap he).trans_eq ?_)
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      ring
  have hm : shell z ≤ ((4*k:ℕ) : ℤ) := by
    refine le_trans (sum_le_sum (g := fun _ => (k:ℤ)) (fun i _ => ?_)) ?_
    · have := mem_tile.mp hz i
      rw [abs_eq_max_neg]
      omega
    · simp [Axis]
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using aux (4*k) z hm hz hp

theorem point_step (k : ℕ) (x : Box n) (z : Site) (i : Axis) :
    point k n x (z + basis i) = point k n x z + unit (dilate k n) i := by
  funext j
  by_cases h : j = i <;> simp [point,basis,unit,h,add_assoc]

def seam (k : ℕ) (z : Site) (i : Axis) : Site := Function.update z i (-(k:ℤ))

theorem seam_mem {z : Site} (hz : z ∈ tile k) (i : Axis) : seam k z i ∈ tile k := by
  refine mem_tile.mpr fun j => ?_
  by_cases hj : j = i
  · subst j
    simp [seam]
  · simpa [seam,hj] using mem_tile.mp hz j

theorem next_cell (x : Box n) (z : Site) (i : Axis) (hi : z i = k) :
    point k n x z + unit (dilate k n) i =
      point k n (x + unit n i) (seam k z i) := by
  have ht : anchor k n (x + unit n i) =
      anchor k n x + (2*k+1) • unit (dilate k n) i := (rectangle k n).step x i
  unfold point
  rw [ht]
  funext j
  by_cases hj : j = i
  · subst j
    simp [unit,seam,hi]
    ring
  · simp [unit,seam,hj]

/-- Every link in the coordinate tree is fixed to the identity.
Higher ranks are traversed later on the way out of the anchor. -/
def Rooted (k : ℕ) (r : Box n → Rank) (U : Field (Box (dilate k n)) SU2) : Prop :=
  ∀ (x : Box n) z, z ∈ tile k → ∀ i, z i < (k:ℤ) →
     (∀ j, r x i < r x j → z j = 0) → U (point k n x z,i) = 1

/-- Only squares with an internal step along the second axis of the pair. -/
def Control (k : ℕ) (U : Field (Box (dilate k n)) SU2) (D : Box n → ℝ) : Prop :=
  ∀ (x : Box n) z, z ∈ tile k → ∀ i j, z j < (k:ℤ) →
     curve (unit _) U (point k n x z) (i,false) (j,false) ≤ D x

variable {U : Field (Box (dilate k n)) SU2} {r : Box n → Rank} {D : Box n → ℝ}

theorem Control.step (hc : Control k U D) (x : Box n) {z : Site} (hz : z ∈ tile k)
    (i j : Axis) (hj : z j < k) :
    gap (U (point k n x z,i)) (U (point k n x (z + basis j),i)) ≤ D x +
      gap (U (point k n x z,j)) 1 +
      gap (U (point k n x z + unit (dilate k n) i,j)) 1 := by
  have he := hc x z hz i j hj
  rw [← unit_rect] at he
  simp only [rect,run,lengthVec,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
    add_zero,mul_one,CenteredWords.read,delta,Bool.false_eq_true,ite_false] at he
  rw [point_step]
  generalize U (point k n x z,i) = a, U (point k n x z,j) = b,
      U (point k n x z + unit (dilate k n) i,j) = c,
      U (point k n x z + unit (dilate k n) j,i) = d at *
  have ha : gap a (a*c) = gap c 1 := by rw [symm, ← left a c 1,mul_one]
  have hb : gap (b*d) d = gap b 1 := by rw [← right b 1 d,one_mul]
  have ht := triangle a (a*c) d
  rw [ha] at ht
  have hu := triangle (a*c) (b*d) d
  rw [hb] at hu
  linarith only [ht,hu,he]

theorem Rooted.inside (hr : Rooted k r U) (hc : Control k U D) (hd : ∀ x, 0 ≤ D x)
    (x : Box n) {z : Site} (hz : z ∈ tile k) (i : Axis) (hi : z i < k) :
    gap (U (point k n x z,i)) 1 ≤ 4 * (k:ℝ) * D x := by
  refine travel (r x) (fun j => r x i < r x j) (fun y => y i < k)
    (fun y => U (point k n x y,i)) 1 (hd x) ?_ (hr x · · i) ?_ hz hi
  · intro w j v hw hj hs
    rwa [hs i (by rintro rfl; exact lt_irrefl _ hj)]
  · intro w j hw hp hij hj last
    have hh := hr x w hw j hj fun l hl => last l (lt_trans hij hl) hl
    have hne : j ≠ i := by rintro rfl; exact lt_irrefl _ hij
    have hh' := hr x (w + basis i) (in_tile hw hp) j (by simp [basis,hne,hj]) (by
      intro l hl
      have hli : l ≠ i := by rintro rfl; exact hl.not_gt hij
      simp [basis,hli,last l (lt_trans hij hl) hl])
    rw [point_step] at hh'
    refine (hc.step x hw i j hj).trans ?_
    simp [hh,hh',gap]

def central (k : ℕ) (i : Axis) : Site := Function.update (0 : Site) i k

def mainLink (k : ℕ) (U : Field (Box (dilate k n)) SU2) : Field (Box n) SU2 :=
  fun l => U (point k n l.1 (central k l.2),l.2)

def spread (k : ℕ) : ℝ := 4*k*(1+4*k)

theorem spread_nonneg (k : ℕ) : 0 ≤ spread k := by unfold spread; positivity

theorem Rooted.across (hr : Rooted k r U) (hc : Control k U D) (hd : ∀ x, 0 ≤ D x)
    (x : Box n) {z : Site} (hz : z ∈ tile k) (i : Axis) (hi : z i = k) :
    gap (U (point k n x z,i)) (mainLink k U (x,i)) ≤
      spread k * (D x + D (x + unit n i)) := by
  rw [spread,mul_assoc]
  have h0 := hd x
  have h1 := hd (x + unit n i)
  refine travel (r x) (fun j => j ≠ i) (fun y => y i = k)
    (fun y => U (point k n x y,i)) _ (by positivity) ?_ ?_ ?_ hz hi
  · intro w j v hw hj hs
    rwa [hs i (Ne.symm hj)]
  · intro w _ hw hs
    have hh : w = central k i := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [central,hw]
      · simp [central,hj,hs j hj]
    rw [hh]
    rfl
  · intro w j hw hp hij hj _
    have ha := hr.inside hc hd x hw j hj
    have hb := hr.inside hc hd (x+unit n i) (seam_mem hw i) j
      (by simpa [seam,hij] using hj)
    rw [← next_cell x w i hp] at hb
    refine (hc.step x hw i j hj).trans ?_
    linarith only [ha,hb,h1]

def replica (k : ℕ) (V : Field (Box n) SU2) (x : Box n) (z : Site) (i : Axis) : SU2 :=
  if z i = k then V (x,i) else 1

theorem Rooted.close (hr : Rooted k r U) (hc : Control k U D) (hd : ∀ x, 0 ≤ D x)
    (x : Box n) {z : Site} (hz : z ∈ tile k) (i : Axis) :
    gap (U (point k n x z,i)) (replica k (mainLink k U) x z i) ≤
      spread k * (D x + D (x + unit n i)) := by
  unfold replica
  split
  · exact hr.across hc hd x hz i ‹_›
  · have hh := mem_tile.mp hz i
    refine (hr.inside hc hd x hz i (by omega)).trans ?_
    have h0 := hd x
    have h1 := hd (x + unit n i)
    unfold spread
    apply mul_le_mul _ _ h0 (by positivity)
    · exact le_mul_of_one_le_right (by positivity) (by linarith)
    · exact le_add_of_nonneg_right h1

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge
