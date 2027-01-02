import Mettapedia.QuantumTheory.YangMills.SU2RectangularTrace

/-!
# A finite size test on actual centered Wilson integrals

The mesh uses pairs of lattice spacings. One doubling can move through
arbitrary intermediate rectangles, provided that each increase is along
one axis and the changing length admits an even half period. The cost
is a weighted average of failure of purity in the actual trace.
-/

set_option autoImplicit false
noncomputable section

open Finset Real
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2PurityTest

open SU2RectangularTrace CenteredConnectors SU2CenteredBlock

/-- Each unit represents two terminal sites. -/
abbrev Size := Axis → ℕ+

def mesh (x : Size) (i : Axis) := 2 * (x i : ℕ)

instance mesh_ne (x : Size) (i : Axis) : NeZero (mesh x i) :=
  ⟨by unfold mesh; exact Nat.mul_ne_zero (by decide) (x i).ne_zero⟩

theorem mesh_even (x : Size) (i : Axis) : Even (mesh x i) := by
  simp [mesh]

def vol (x : Size) := ∏ i, (mesh x i : ℝ)

theorem pos (x : Size) : 0 < vol x :=
  prod_pos fun i _ => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (mesh x i))

theorem vol_mono : Monotone vol := by
  intro x y he
  refine prod_le_prod₀ (by intros; positivity) (fun i _ => ?_)
  exact_mod_cast Nat.mul_le_mul_left 2 (show (x i : ℕ) ≤ (y i : ℕ) from he i)

def Aligned (i : Axis) (x y : Size) := ∀ j, j ≠ i → y j = x j

theorem Aligned.lengths {x y : Size} {i : Axis} (he : Aligned i x y) :
    ∀ j, j ≠ i → mesh y j = mesh x j := fun j hj => by rw [mesh,mesh,he j hj]

theorem Aligned.ratio {x y : Size} {i : Axis} (he : Aligned i x y)
    (a : ℝ) (ha : (mesh x i : ℝ) * a = mesh y i) : vol y = vol x * a := by
  have hn : ∏ j ∈ univ.erase i, (mesh y j : ℝ) =
      ∏ j ∈ univ.erase i, (mesh x j : ℝ) :=
    prod_congr rfl fun j hj => by rw [he.lengths j (mem_erase.mp hj).1]
  unfold vol
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => (mesh x j : ℝ))
    (mem_univ i),hn,← ha]
  ring

variable (β : ℝ) (r : Schedule)

def Z (x : Size) := partition β r (mesh x)
def pressure (x : Size) := log (Z β r x) / vol x

theorem pressure_axis {i : Axis} {x y : Size} (he : Aligned i x y) (hi : x i < y i) :
    pressure β r y ≤ pressure β r x := by
  have h : (mesh x i : ℝ) < mesh y i := by
    exact_mod_cast Nat.mul_lt_mul_of_pos_left (show (x i : ℕ) < (y i : ℕ) from hi)
      (by decide : 0 < 2)
  have hx : (0 : ℝ) < mesh x i := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (mesh x i))
  let a := (mesh y i : ℝ) / mesh x i - 1
  have ha : 0 < a := sub_pos.mpr ((one_lt_div hx).mpr h)
  have hl : (mesh x i : ℝ)*(1+a) = mesh y i := by
    unfold a
    field_simp
    ring
  have hh := period_increase β r i he.lengths (mesh_even x i) (mesh_even y i) ha hl
  unfold pressure Z
  rw [div_le_div_iff₀ (pos y) (pos x), he.ratio (1+a) hl]
  exact (mul_le_mul_of_nonneg_right hh (pos x).le).trans_eq (by ring)

theorem pressure_anti : Antitone (pressure β r) := by
  intro x y he
  let z (s : Finset Axis) : Size := fun i => if i ∈ s then y i else x i
  have hh (s : Finset Axis) : pressure β r (z s) ≤ pressure β r x := by
    induction s using Finset.induction_on with
    | empty => simp [z]
    | @insert i s hi ih =>
      have hw : Aligned i (z s) (z (insert i s)) := by
        intro j hj
        simp [z,hj]
      rcases (he i).eq_or_lt with h|h
      · have ht : z (insert i s) = z s := by
          funext j
          by_cases hj : j = i
          · subst j; simp [z,h,hi]
          · exact hw _ hj
        rwa [ht]
      · exact (pressure_axis β r hw (by simpa [z,hi] using h)).trans ih
  simpa [z] using hh univ

def dbl (i : Axis) (x : Size) := Function.update x i (x i * 2)
def twice (x : Size) : Size := fun i => x i * 2
def cube (t : ℕ+) : Size := fun _ => t

theorem dbl_aligned (i : Axis) (x : Size) : Aligned i x (dbl i x) := by
  intro j hj
  simp [dbl,hj]

theorem mesh_dbl (i : Axis) (x : Size) : mesh (dbl i x) i = mesh x i * 2 := by
  simp [mesh,dbl,mul_assoc]

theorem mesh_twice (i : Axis) (x : Size) : mesh (twice x) i = mesh x i * 2 := by
  simp [mesh,twice,mul_assoc]

theorem vol_twice (x : Size) : vol (twice x) = 16 * vol x := by
  simp only [vol,mesh_twice,Nat.cast_mul,Nat.cast_ofNat,prod_mul_distrib,prod_const,
    card_univ,CenteredConnectors.Axis,Fintype.card_fin]
  ring

theorem all_double (x : Size) : TransferDefect.double dbl x = twice x := by
  funext i
  fin_cases i <;> simp [TransferDefect.double,dbl,twice]

theorem commute (i j : Axis) : Function.Commute (dbl i) (dbl j) := by
  intro x
  by_cases h : i = j
  · rw [h]
  funext k
  by_cases hi : k = i
  · subst k; simp [dbl,h]
  by_cases hj : k = j
  · subst k; simp [dbl,hi]
  simp [dbl,hi,hj]

open TransferDefect

def F (x : Size) := log (Z β r x)

theorem axial_step (i : Axis) (x : Size) :
    0 ≤ axial dbl (F β r) i x ∧ (axial dbl (F β r) i x ≤ 1/10 →
      axial dbl (F β r) i (dbl i x) ≤ 16/25 * (axial dbl (F β r) i x)^2) := by
  obtain ⟨ι,a,ha⟩ := generated_spectrum β r (mesh x) i
  have he : Aligned i x (dbl i (dbl i x)) :=
    fun j hj => ((dbl_aligned i (dbl i x)) j hj).trans (dbl_aligned i x j hj)
  have hz := ha (mesh x) (fun _ _ => rfl) (mesh_even x i)
  have hu := ha _ (dbl_aligned i x).lengths (mesh_even _ i)
  have hv := ha _ he.lengths (mesh_even _ i)
  simp only [mesh_dbl,pow_mul] at hu hv
  exact CompactTransferGap.CompactSpectral.trace_defect _ (fun _ => (mesh_even x i).pow_nonneg _)
    hz hu hv (partition_pos β r _) (partition_pos β r _)

def delta (t : ℕ+) := defect dbl (F β r) (cube t)

theorem delta_nonneg (t : ℕ+) : 0 ≤ delta β r t :=
  TransferDefect.nonneg dbl (F β r) (axial_step β r) (cube t)

theorem delta_eq (t : ℕ+) :
    delta β r t = 16 * F β r (cube t) - F β r (cube (t*2)) := by
  rw [delta,defect,all_double]
  rfl


/-- The box coordinates on a path are in units of four terminal sites.
Each step can increase its chosen side by any positive number of units. -/
structure Path (t : ℕ+) where
  count : ℕ
  site : ℕ → Size
  axis : ℕ → Axis
  start : site 0 = cube t
  stop : site count = cube (t*2)
  step : ∀ j < count, Aligned (axis j) (site j) (site (j+1))
  grow : ∀ j < count, site j (axis j) < site (j+1) (axis j)

namespace Path
variable {t : ℕ+} (p : Path t)

def rect (j : ℕ) := twice (p.site j)
def short (j : ℕ) := Function.update (p.rect j) (p.axis j) (p.site j (p.axis j))
def long (j : ℕ) := dbl (p.axis j) (p.rect j)

theorem ordered {i j : ℕ} (h : i ≤ j) (hj : j ≤ p.count) : p.site i ≤ p.site j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih =>
    refine (ih (Nat.le_of_succ_le hj)).trans fun l => ?_
    by_cases hl : l = p.axis k
    · subst l; exact (p.grow k hj).le
    · exact (p.step k hj l hl).symm.le

theorem short_bound {j : ℕ} (hj : j < p.count) : cube t ≤ p.short j := by
  have hh : cube t ≤ p.site j := p.start ▸ p.ordered (Nat.zero_le j) hj.le
  intro i
  refine (hh i).trans ?_
  by_cases hi : i = p.axis j
  · subst i; simp [short]
  · simp [short,hi,rect,twice]

theorem rect_bound {j : ℕ} (hj : j ≤ p.count) : p.rect j ≤ p.rect p.count :=
  fun i => Nat.mul_le_mul_right 2 (show (p.site j i : ℕ) ≤ p.site p.count i from p.ordered hj le_rfl i)

theorem short_eq {j : ℕ} :
    Aligned (p.axis j) (p.rect j) (p.short j) :=
  fun i hi => by simp [short,hi]

theorem short_period (j : ℕ) : mesh (p.short j) (p.axis j) * 2 = mesh (p.rect j) (p.axis j) := by
  rw [rect, mesh_twice]
  simp [mesh,short]

theorem next_aligned {j : ℕ} (hj : j < p.count) :
    Aligned (p.axis j) (p.rect j) (p.rect (j+1)) :=
  fun i hi => by simp only [rect,twice,p.step j hj i hi]

def stretch (j : ℕ) :=
  (mesh (p.rect (j+1)) (p.axis j) : ℝ) / mesh (p.rect j) (p.axis j) - 1

theorem stretch_pos {j : ℕ} (hj : j < p.count) : 0 < p.stretch j := by
  have hp : (0 : ℝ) < mesh (p.rect j) (p.axis j) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  rw [stretch,sub_pos,one_lt_div hp]
  exact_mod_cast Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_right (show (p.site j (p.axis j) : ℕ) < p.site (j+1) (p.axis j)
      from p.grow j hj) (by decide : 0 < 2)) (by decide : 0 < 2)

theorem stretch_eq (j : ℕ) :
    (mesh (p.rect j) (p.axis j) : ℝ) * (1+p.stretch j) =
      mesh (p.rect (j+1)) (p.axis j) := by
  have hp : (0 : ℝ) < mesh (p.rect j) (p.axis j) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  unfold stretch
  field_simp
  ring

theorem read_next {j : ℕ} (hj : j < p.count) :
    Purity.Read (p.stretch j) (Z β r (p.short j)) (Z β r (p.rect j))
      (Z β r (p.rect (j+1))) (Z β r (p.long j)) :=
  SU2RectangularTrace.read β r (p.axis j) p.short_eq.lengths (p.next_aligned hj).lengths
    (dbl_aligned _ _).lengths (mesh_even _ _) (mesh_even _ _)
    (p.short_period j) (mesh_dbl _ _).symm (p.stretch_pos hj) (p.stretch_eq j)

def v (j : ℕ) : ℝ := vol (p.rect p.count) / vol (p.rect j)

theorem v_step {j : ℕ} (hj : j < p.count) :
    p.v (j+1) = p.v j / (1 + p.stretch j) := by
  rw [v,v,(p.next_aligned hj).ratio _ (p.stretch_eq j),div_div]

theorem endpoints : p.rect 0 = cube (t*2) ∧ p.rect p.count = cube (t*2*2) :=
  ⟨by rw [rect,p.start]; rfl, by rw [rect,p.stop]; rfl⟩


theorem v_zero : p.v 0 = 16 := by
  rw [v,rect,rect,p.start,p.stop,show cube (t*2) = twice (cube t) from rfl,vol_twice]
  exact mul_div_cancel_right₀ _ (pos _).ne'

theorem half_pressure {j : ℕ} (hj : j < p.count) :
    2*p.v j*log (Z β r (p.short j)) ≤ 256 * log (Z β r (cube t)) := by
  have hw : vol (p.rect p.count) = 256 * vol (cube t) := by
    rw [rect, p.stop,show cube (t*2) = twice (cube t) from rfl,vol_twice,vol_twice]
    ring
  have he : vol (p.rect j) = vol (p.short j) * 2 := by
    have hh : Aligned (p.axis j) (p.short j) (p.rect j) :=
      fun i hi => (p.short_eq i hi).symm
    exact hh.ratio _ (by exact_mod_cast p.short_period j)
  have hc := pressure_anti β r (p.short_bound hj)
  unfold pressure at hc
  rw [div_le_div_iff₀ (pos _) (pos _)] at hc
  rw [v,hw,he]
  have hs := pos (p.short j)
  field_simp
  nlinarith only [hc]

/-- Purity loss averaged by the drop in relative volume. -/
def mean : ℝ :=
  (∑ j ∈ range p.count, (p.v j - p.v (j+1)) *
    Purity.loss (Z β r (p.rect j)) (Z β r (p.long j))) / 15

theorem compare {K : ℝ} (hk : 0 < K) (ha : 1 ≤ K*(16 * delta β r t)) :
    log (16 * delta β r t + delta β r (t*2)) - log (16 * delta β r t) ≤
      (1+17*K)*(15*p.mean β r)+15*(K/4000) := by
  refine Purity.staircase (n := p.count) p.v (fun j => Z β r (p.rect j))
    (fun j => Z β r (p.short j)) (fun j => Z β r (p.long j)) p.stretch
    (256 * log (Z β r (cube t))) p.v_zero (div_self (pos _).ne') (fun j hj => p.v_step hj)
    (fun j hj => (one_le_div (pos _)).mpr (vol_mono (p.rect_bound hj.le)))
    (fun j hj => p.read_next β r hj) (fun j hj => p.half_pressure β r hj)
    hk ha ?_ ?_ ?_
  · rw [p.endpoints.1,delta_eq]; unfold F; ring
  · rw [p.endpoints.1,p.endpoints.2,delta_eq]; rfl
  · unfold mean; ring

end Path


/-- Paths exist at every starting size. The four whole-side jumps
can also be subdivided. -/
def corners (t : ℕ+) : Path t where
  count := 4
  site j := fun i => if i.val < j then t*2 else t
  axis j := ⟨j%4, Nat.mod_lt _ (by decide)⟩
  start := by funext i; simp; rfl
  stop := by
    funext i
    simp [i.isLt]; rfl
  step := by
    intro j hj l hl
    have hn : l.val ≠ j := by
      intro he
      apply hl
      exact Fin.ext (he.trans (Nat.mod_eq_of_lt hj).symm)
    simp only [show l.val < j + 1 ↔ l.val < j by omega]
  grow := by
    intro j hj
    simp [Nat.mod_eq_of_lt hj]

variable {t : ℕ+} {n : ℕ}

/-- An interval test on actual partition functions. A path is used
only at the indices less than n. -/
theorem range_test (p : ∀ j : ℕ, Path (t*2^j))
    (hme : ∑ j ∈ range n, (p j).mean β r ≤ (n:ℝ)/6000) :
    (∃ i ≤ n, delta β r (t*2^i) < 1/18) ∨
      delta β r (t*2^n) ≤ delta β r t * Real.exp (-(n:ℝ)/14) := by
  have hh (i : ℕ) (hi : i < n) (ha : 1/18 ≤ delta β r (t*2^i))
      (hc : 1/18 ≤ delta β r (t*2^(i+1))) :=
    (p i).compare β r (by norm_num : (0:ℝ) < 9/8) (by linarith)
  have he := Purity.range_test (n := n) (fun j => delta β r (t*2^j))
    (fun j => (p j).mean β r) (fun i hi ha hc => by
      rw [pow_succ,← mul_assoc]
      exact (hh i hi ha hc).trans_eq (by ring)) hme
  simpa only [pow_zero,mul_one] using he

/-- A stronger purity requirement gives the smaller defect directly,
with no lower bound on the starting side beyond positivity. -/
theorem seed (p : ∀ j : ℕ, Path (t*2^j))
    (hme : ∑ j ∈ range n, (p j).mean β r ≤ (n:ℝ)/65536)
    (hstart : delta β r t * Real.exp (-(n:ℝ)/6) ≤ 1/100) :
    ∃ i ≤ n, delta β r (t*2^i) ≤ 1/100 := by
  have he := Purity.range_bound (p := 1+17*(25/4)) (q := (25/4)/4000)
    (by norm_num : (0:ℝ) < 1/100) (n := n) (fun j => delta β r (t*2^j))
    (fun j => (p j).mean β r) (fun i _ ha _ => by
      rw [pow_succ,← mul_assoc]
      exact (p i).compare β r (by norm_num : (0:ℝ) < 25/4) (by linarith))
  rcases he with ⟨i,hi,hu⟩|hu
  · exact ⟨i,hi,hu.le⟩
  · refine ⟨n,le_rfl,?_⟩
    simp only [pow_zero,mul_one] at hu
    exact hu.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith only [hme,Nat.cast_nonneg (α := ℝ) n])) (delta_nonneg β r t)).trans hstart)

theorem decay (t : ℕ+) (ht : delta β r t ≤ 1/100) (k : ℕ) :
    90 * delta β r (t*2^k) ≤ (9/10)^(2^k) := by
  have h (j : ℕ) : (double dbl)^[j] (cube t) = cube (t*2^j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, all_double,pow_succ,← mul_assoc]
      rfl
  have hu := iterate dbl (F β r) commute (axial_step β r) (cube t) ht k
  rw [h] at hu
  exact hu

theorem decay_of_mean (p : ∀ j : ℕ, Path (t*2^j))
    (hme : ∑ j ∈ range n, (p j).mean β r ≤ (n:ℝ)/65536)
    (hstart : delta β r t * Real.exp (-(n:ℝ)/6) ≤ 1/100) :
    ∃ i ≤ n, ∀ k : ℕ, 90 * delta β r (t*2^(i+k)) ≤ (9/10)^(2^k) := by
  obtain ⟨i,hi,hu⟩ := seed β r p hme hstart
  refine ⟨i,hi,fun k => ?_⟩
  rw [pow_add,← mul_assoc]
  exact decay β r _ hu k


theorem axial_le (i : Axis) (x : Size) :
    axial dbl (F β r) i x ≤ defect dbl (F β r) x := by
  have he : dbl i x ≤ twice x := by
    intro j
    by_cases hj : j = i
    · subst j; simp [dbl,twice]
    · simp [dbl,twice,hj]
  have hv : vol (dbl i x) = vol x * 2 :=
    (dbl_aligned i x).ratio 2 (by exact_mod_cast (mesh_dbl i x).symm)
  have hc := pressure_anti β r he
  unfold pressure at hc
  rw [div_le_div_iff₀ (pos _) (pos _),vol_twice,hv] at hc
  have hm := (axial_step β r i x).1
  unfold defect axial F at *
  rw [all_double]
  apply le_of_mul_le_mul_left _ (pos x)
  nlinarith only [hc, mul_nonneg (pos x).le hm]

theorem zero_partition (x : Size) : Z 0 r x = 1 := by
  rw [Z, partition_eq]
  unfold SU2RectangularTrace.Z
  simp [wilson]

theorem zero_mean {u : ℕ+} (p : Path u) : p.mean 0 r = 0 := by
  simp [Path.mean, Purity.loss, zero_partition]

end Mettapedia.QuantumTheory.YangMills.SU2PurityTest

open MeasureTheory
open scoped InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.CompactTransferGap.CompactSpectral

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T : H →L[ℝ] H} (hs : T.IsSymmetric) {b : HilbertBasis ι ℝ H}
  {e : ι → ℝ} (hb : ∀ i, T (b i) = e i • b i)

include hs hb in
theorem eigenvalue_index {v : H} {a : ℝ} (hv : v ≠ 0) (he : T v = a • v) :
    ∃ i, e i = a := by
  by_contra! h
  apply hv
  apply b.repr.injective
  ext i
  have hc := hs (b i) v
  change ⟪T (b i),v⟫_ℝ = ⟪b i,T v⟫_ℝ at hc
  rw [hb,he,real_inner_smul_left,real_inner_smul_right] at hc
  rw [b.repr_apply_apply,map_zero]
  exact (mul_eq_zero.mp (show (e i - a) * ⟪b i,v⟫_ℝ = 0 by rw [sub_mul,hc,sub_self])).resolve_left
    (sub_ne_zero.mpr (h i))


/-- Small log loss bounds each other weight relative to a largest one. -/
theorem power_separation {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {A B ε : ℝ}
    (hA : HasSum w A) (hB : HasSum (fun i => (w i)^2) B)
    (ha : 0 < A) (hd : 2*log A - log B ≤ ε) (hb : 0 < B) (hε : ε ≤ 1/2)
    {i j : ι} (hi : ∀ l, w l ≤ w i) (hj : j ≠ i) :
    w j ≤ 2*ε*w i := by
  classical
  have hc : B ≤ w i * A := by
    refine hasSum_le (fun l => ?_) hB (hA.mul_left _)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hi l) (hw l)
  have he : (1-ε)*A ≤ w i := by
    have hu := one_sub_inv_le_log_of_pos (show 0 < A^2/B by positivity)
    rw [log_div (by positivity) hb.ne',log_pow,inv_div] at hu
    push_cast at hu
    have ht : 1-ε ≤ B/A^2 := by linarith
    rw [le_div_iff₀ (by positivity)] at ht
    apply le_of_mul_le_mul_right _ ha
    nlinarith only [ht,hc]
  have hu := (hA.summable.sum_le_tsum {i,j} (fun l _ => hw l)).trans_eq hA.tsum_eq
  rw [sum_pair hj.symm] at hu
  have hx : (1-ε)*w j ≤ ε*w i := by
    linarith only [he,mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ 1-ε)]
  linarith only [hx,mul_le_mul_of_nonneg_right hε (hw j)]

variable [CompleteSpace H]

include hs hb in
theorem spectral_power (hc : IsCompactOperator T) {n : ℕ} (hn : Even n) (hn' : n ≠ 0)
    {A B ε r : ℝ} (hr : 0 < r)
    (hrv : ∃ v, v ≠ 0 ∧ T v = r • v)
    (hrm : ∀ t ∈ spectrum ℝ T, |t| ≤ r)
    (hA : HasSum (fun i => (e i)^n) A)
    (hB : HasSum (fun i => ((e i)^n)^2) B)
    (ha : 0 < A) (hb' : 0 < B)
    (h0 : 0 ≤ ε) (hε : ε ≤ 1/2) (hd : 2*log A - log B ≤ ε) :
    ∀ t ∈ spectrum ℝ T, t = r ∨ |t|^n ≤ 2*ε*r^n := by
  obtain ⟨v,hv,he⟩ := hrv
  obtain ⟨i,hi⟩ := eigenvalue_index hs hb hv he
  have hmax (l) : |e l| ≤ r := by
    by_cases hz : e l = 0
    · simpa [hz] using hr.le
    apply hrm
    apply (hc.hasEigenvalue_iff_mem_spectrum hz).mp
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (hb l), b.orthonormal.ne_zero l⟩
  have hu (l) : e l ^ n ≤ e i ^ n := by
    rw [hi, ← abs_of_nonneg (hn.pow_nonneg (e l)),abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hmax l) n
  intro t ht
  by_cases hh : t = r
  · exact Or.inl hh
  right
  by_cases ht0 : t = 0
  · rw [ht0,abs_zero,zero_pow hn']
    positivity
  obtain ⟨x,hx,hx0⟩ := ((hc.hasEigenvalue_iff_mem_spectrum ht0).mpr ht).exists_hasEigenvector
  obtain ⟨j,hj⟩ := eigenvalue_index hs hb hx0 (Module.End.mem_eigenspace_iff.mp hx)
  have hj' : j ≠ i := fun h => hh (hj.symm.trans (h ▸ hi))
  have hs' := power_separation (fun l => hn.pow_nonneg (e l)) hA hB ha hd hb' hε hu hj'
  rw [← abs_pow,abs_of_nonneg (hn.pow_nonneg _),← hj,← hi]
  exact hs'


end Mettapedia.QuantumTheory.YangMills.CompactTransferGap.CompactSpectral

namespace Mettapedia.QuantumTheory.YangMills.SU2PurityTest

open CompactTransferGap SU2RectangularTrace SU2CenteredBlock CenteredConnectors
open TransferDefect

abbrev Spatial (L : ℕ) := SU2RectangularTrace.Space (fun _ => L)
abbrev Slice (L : ℕ) [NeZero L] := IntegralKernel.Hilbert (volume : Measure (Row (Spatial L)))

def transfer (β : ℝ) (L : ℕ) [NeZero L] : Slice L →L[ℝ] Slice L :=
  IntegralKernel.operator volume (kernel (basis (fun _ => L)) β)

/-- A positive simple leading eigenvalue. The power in the bound measures
the separation in units of a chosen number of fine time steps. -/
def Separated (β : ℝ) (L : ℕ) [NeZero L] (steps : ℕ) : Prop :=
  ∃ (ρ : ℝ) (u : Slice L), 0 < ρ ∧ ‖u‖ = 1 ∧ transfer β L u = ρ • u ∧
    (∀ v, transfer β L v = ρ • v → ∃ c : ℝ, v = c • u) ∧
    ∀ a ∈ spectrum ℝ (transfer β L), a = ρ ∨ |a|^steps ≤ 9/10 * ρ^steps

variable (β : ℝ) (r : Schedule)

private theorem edge_kernel_pos {X : Type} [AddCommGroup X] [Fintype X]
    (e : Fin 3 → X) (U V : Row X) : 0 < kernel e β (U,V) := by
  have hj : Continuous (fun p : (Row X × Row X) × Times X => edge e β p.1.1 p.1.2 p.2) := by
    unfold edge surface crossing
    fun_prop
  have hp : Continuous (fun g : Times X => ((U,V),g)) := continuous_const.prodMk continuous_id
  have hc : Continuous (edge e β U V) := by
    have h := hj.comp hp
    simpa only [Function.comp_def] using! h
  exact WilsonBlockElimination.partition_pos volume ⟨edge e β U V, hc⟩ (fun _ => Real.exp_pos _)

theorem power_gap (L : ℕ) [NeZero L] (hL : Even L) {m k : ℕ} (hm : L = m*2^k)
    (hd : 2*log (integral (basis (fun _ => L)) L β) -
          log (integral (basis (fun _ => L)) (L*2) β) ≤ (9/10)^(2^k)/90) :
    Separated β L m := by
  let e := basis (fun _ => L)
  let K := kernel e β
  have hp (U V : Row (Spatial L)) : 0 < K (U,V) :=
    edge_kernel_pos β e U V
  obtain ⟨p,_,hmin⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (Set.univ : Set (Row (Spatial L) × Row (Spatial L))).Nonempty)
    K.continuous.continuousOn
  obtain ⟨ρ,δ,u,hr,h0,_,_,hun,hu,hmax,hsim⟩ :=
    IntegralKernel.positive_kernel_spectral_gap volume K (symmetric e β)
      (hp p.1 p.2) (fun U V => hmin (Set.mem_univ (U,V)))
  let v : Slice L := ContinuousMap.toLp 2 volume ℝ u
  refine ⟨ρ,v,hr,hun,hu,hsim,?_⟩
  have hv : v ≠ 0 := by
    intro hz
    have hh : ‖v‖ = 1 := hun
    simp [hz] at hh
  have htop : ∀ a ∈ spectrum ℝ (transfer β L), |a| ≤ ρ := by
    intro a ha
    rcases hmax a ha with h|h
    · rw [h,abs_of_pos hr]
    · nlinarith
  obtain ⟨ι,b,a,hb,ht⟩ := even_spectrum e β
  have ht2 := ht (L*2) (hL.mul_right 2)
  simp_rw [pow_mul] at ht2
  have hpos (t : ℕ) [NeZero t] : 0 < integral e t β :=
    WilsonBlockElimination.partition_pos volume _ (fun _ => Real.exp_pos _)
  have he : (9/10:ℝ)^(2^k:ℕ)/90 ≤ 1/2 := by
    have hh : (9/10:ℝ)^(2^k:ℕ) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hg := CompactSpectral.spectral_power (IntegralKernel.symmetric_operator volume K
      (symmetric e β)) hb (IntegralKernel.compact_operator volume K)
    hL (NeZero.ne L) hr ⟨v,hv,hu⟩ htop (ht L hL) ht2 (hpos L) (hpos (L*2))
    (by positivity) he hd
  intro t ht
  rcases hg t ht with h|h
  · exact Or.inl h
  right
  apply le_of_pow_le_pow_left₀ (show (2:ℕ)^k ≠ 0 by positivity) (by positivity)
  rw [← pow_mul, mul_pow, ← pow_mul, ← hm]
  have hn : (0:ℝ) ≤ (9/10)^(2^k:ℕ) := by positivity
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hn]) (by positivity))

abbrev side (r : Schedule) (t : ℕ+) := periods (mesh (cube t)) r 0

theorem side_eq (t : ℕ+) : side r t = factor r * (2 * t.val) :=
  lengths _ r 0

theorem side_mul (t : ℕ+) (k : ℕ) : side r (t*2^k) = side r t * 2^k := by
  rw [side_eq,side_eq]
  simp [mul_assoc]

theorem axial_log_traces (t : ℕ+) :
    let L := side r t
    let e := basis (fun _ => L)
    axial dbl (F β r) 0 (cube t) =
       2 * log (integral e L β) - log (integral e (L*2) β) := by
  have he : shape (side r t) (fun _ => side r t) = periods (mesh (cube t)) r := by
    funext j
    cases j using Fin.cases <;> simp [shape,lengths,mesh,cube]
  have hu : shape (side r t*2) (fun _ => side r t) =
      periods (mesh (dbl 0 (cube t))) r := by
    funext j
    cases j using Fin.cases
    · simp [shape,lengths,mesh,dbl,cube,mul_assoc]
    · simp [shape,lengths,mesh,dbl,cube]
  dsimp only
  unfold axial F Z
  rw [partition_eq,partition_eq,← time_first,← time_first]
  congr 2
  · congr 2; exact he.symm
  · exact (permute β _ _ (Equiv.refl _) (fun j => congrFun hu.symm j))

theorem gap_of_seed (t : ℕ+) (ht : delta β r t ≤ 1/100) (k : ℕ) :
    Separated β (side r (t*2^k)) (side r t) := by
  have hn : Even (side r (t*2^k)) := by
    rw [side_eq]
    exact (even_two.mul_right _).mul_left _
  apply power_gap β _ hn (side_mul r t k)
  have he := axial_le β r 0 (cube (t*2^k))
  rw [axial_log_traces] at he
  refine he.trans ?_
  change delta β r (t*2^k) ≤ _
  linarith only [decay β r t ht k]

/-- Passing the averaged test gives a simple positive leading eigenvalue
and a bound on the entire remaining spectrum of the original transfer
operator. The same number of fine steps works at every further doubling. -/
theorem gap_of_mean {t : ℕ+} {n : ℕ} (p : ∀ j : ℕ, Path (t*2^j))
    (hme : ∑ j ∈ range n, (p j).mean β r ≤ (n:ℝ)/65536)
    (hstart : delta β r t * Real.exp (-(n:ℝ)/6) ≤ 1/100) :
    ∃ i ≤ n, ∀ k : ℕ, Separated β (side r (t*2^i*2^k)) (side r (t*2^i)) := by
  obtain ⟨i,hi,hu⟩ := seed β r p hme hstart
  exact ⟨i,hi,gap_of_seed β r _ hu⟩


open SU2WilsonBlockPilot (SU2)
open StrongCouplingCrossing (Plane)
open SU2WilsonBlockIntegration (potential_bounds)

private theorem action_range (m : Axis → ℕ) [∀ i, NeZero (m i)]
    (U : CenteredWords.Field (Box m) SU2) :
    0 ≤ action (unit m) U ∧ action (unit m) U ≤ 12 * (∏ i, (m i : ℝ)) := by
  constructor
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => (potential_bounds _).1
  · have hc : Fintype.card (Plane 4) = 6 := by decide
    refine le_trans (b := ∑ _ : Plane 4, ∑ _ : Box m, (2:ℝ))
      (sum_le_sum fun _ _ => sum_le_sum fun _ _ => (potential_bounds _).2) ?_
    simp only [sum_const,card_univ,nsmul_eq_mul,hc,Box,Fintype.card_pi,ZMod.card,Nat.cast_prod]
    norm_num
    linarith

theorem log_bounds (hβ : 0 ≤ β) (x : Size) :
    -(12*β*(factor r:ℝ)^4) * vol x ≤ F β r x ∧ F β r x ≤ 0 := by
  let m := periods (mesh x) r
  let W := wilson (unit m) β
  have he : F β r x = log (∫ U, W U) := by rw [F,Z,partition_eq]; rfl
  have hv : (∏ i, (m i : ℝ)) = (factor r : ℝ)^4 * vol x := by
    simp [m,lengths,prod_mul_distrib,vol,Axis]
  have hw := IntegralKernel.integrable_continuous_fun volume W.continuous
  rw [he]
  constructor
  · refine (le_log_iff_exp_le (show 0 < ∫ U, W U from positive β m)).mpr ?_
    have heq (c : ℝ) : c = ∫ _ : CenteredWords.Field (Box m) SU2, c := by simp
    rw [heq (Real.exp _)]
    refine integral_mono (integrable_const _) hw fun U => exp_le_exp.mpr ?_
    have hl := (action_range m U).2
    rw [hv] at hl
    nlinarith only [mul_le_mul_of_nonneg_left hl hβ]
  · apply log_nonpos (positive β m).le
    have hu : (∫ U, W U) ≤ ∫ _ : CenteredWords.Field (Box m) SU2, (1:ℝ) :=
      integral_mono hw (integrable_const _) fun U =>
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ)
          (action_range m U).1)
    simpa [W,SU2RectangularTrace.Z] using hu

theorem delta_bound (hβ : 0 ≤ β) (t : ℕ+) :
    delta β r t ≤ 12 * β * (2 * (side r t : ℝ))^4 := by
  have hu := (log_bounds β r hβ (cube t)).2
  have hl := (log_bounds β r hβ (cube (t*2))).1
  rw [delta_eq,side_eq]
  have hv : vol (cube (t*2)) = (2 * (t.val:ℝ) * 2)^4 := by
    simp [vol,cube,mesh,Axis,mul_assoc]
  rw [hv] at hl
  push_cast
  linarith

/-- An elementary calibration on spatial sides 2, 4, 8 and so on. -/
theorem small_beta (hβ : 0 ≤ β) (hu : β ≤ 1/307200) (k : ℕ) :
    Separated β (side [] ((1:ℕ+)*2^k)) 2 := by
  have hl : side [] 1 = 2 := by decide
  have h := delta_bound β [] hβ 1
  rw [hl] at h
  norm_num at h
  have hg := gap_of_seed β [] 1 (by linarith) k
  rw [hl] at hg
  exact hg

end Mettapedia.QuantumTheory.YangMills.SU2PurityTest
