import Mettapedia.QuantumTheory.YangMills.PuncturedRepair

/-!
# Local selection of separated cubes with quiet shells

A continuous activation probability detects a large square and checks
an annulus at a second, smaller threshold. For any activation pattern
of positive weight, neighbors form cliques separated by the full check
radius. Any strict ordering therefore selects exactly one center in
each such clique by a local test.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge

open CenteredConnectors CenteredWords SU2CenteredBlock CenteredTileBound
open WilsonPathDispersion (Letter)
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas
open CoverBox (box)

variable {n : Axis → ℕ} {o x y : Box n} {m R r L : ℕ}

def peak (U : Field (Box n) SU2) (x : Box n) : ℝ :=
  univ.sup' univ_nonempty fun p : Letter × Letter => curve (unit n) U x p.1 p.2

theorem curve_le_peak (U : Field (Box n) SU2) (x : Box n) (i j : Letter) :
    curve (unit n) U x i j ≤ peak U x := le_sup' (fun p : Letter × Letter =>
      curve (unit n) U x p.1 p.2) (mem_univ (i,j))

theorem peak_gauge (U : Field (Box n) SU2) (g : Box n → SU2) :
    peak (CenteredWords.gauge (unit n) g U) = peak U := by
  funext x
  apply sup'_congr _ rfl
  rintro ⟨i,j⟩ _
  simp only [← unit_rect,rect,run_gauge]
  rw [add_right_comm x (lengthVec (unit n) [j])]
  simp only [mul_assoc,inv_mul_cancel_left]
  rw [left,← mul_assoc,← mul_assoc,right]

@[fun_prop] theorem peak_continuous (x : Box n) : Continuous (fun U => peak U x) := by
  unfold peak
  have hc : Continuous (univ.sup' univ_nonempty fun p : Letter × Letter =>
      fun U : Field (Box n) SU2 => curve (unit n) U x p.1 p.2) := by
    apply Continuous.finset_sup'
    intro p _
    simp only [← unit_rect,rect,gap]
    fun_prop
  convert hc using 1
  funext U
  rw [Finset.sup'_apply]

/-- Linear interpolation between two deterministic tests. -/
def ramp (a x : ℝ) : ℝ := max 0 (min 1 (2 * x / a - 1))

theorem ramp_mem (a x : ℝ) : ramp a x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem ramp_zero {a x : ℝ} (ha : 0 < a) (h : x ≤ a/2) : ramp a x = 0 := by
  apply max_eq_left
  exact (min_le_right _ _).trans (sub_nonpos.mpr ((div_le_iff₀ ha).mpr (by linarith)))

theorem ramp_one {a x : ℝ} (ha : 0 < a) (h : a ≤ x) : ramp a x = 1 := by
  have he : 1 ≤ 2*x/a - 1 := by
    have := (le_div_iff₀ ha).mpr (show 2*a ≤ 2*x by linarith)
    linarith
  simp [ramp,min_eq_left he]

structure Test where
  inner : ℕ
  outer : ℕ
  wide : 2*inner ≤ outer
  θ : ℝ
  ε : ℝ
  pos : 0 < ε
  small : ε ≤ θ/2

namespace Test

variable (T : Test)

theorem θ_pos : 0 < T.θ := by linarith [T.pos,T.small]

def shell (x : Box n) := box T.outer x \ box T.inner x

def chance (U : Field (Box n) SU2) (x : Box n) : ℝ :=
  ramp T.θ (peak U x) * ∏ y ∈ T.shell x, (1 - ramp T.ε (peak U y))

theorem chance_continuous (x : Box n) : Continuous (fun U => T.chance U x) := by
  have hc (a : ℝ) (y : Box n) : Continuous (fun U => ramp a (peak U y)) := by
    unfold ramp
    fun_prop
  exact (hc T.θ x).mul (continuous_finsetProd _ fun y _ =>
    continuous_const.sub (hc T.ε y))

theorem chance_mem (U : Field (Box n) SU2) (x : Box n) :
    T.chance U x ∈ Set.Icc (0 : ℝ) 1 := by
  have hh (y : Box n) (_ : y ∈ T.shell x) := sub_nonneg.mpr (ramp_mem T.ε (peak U y)).2
  exact ⟨mul_nonneg (ramp_mem _ _).1 (prod_nonneg hh),
    mul_le_one₀ (ramp_mem _ _).2 (prod_nonneg hh) (prod_le_one₀ hh
      (fun _ _ => sub_le_self _ (ramp_mem _ _).1))⟩

variable [∀ i, NeZero (n i)]

def prob (U : Field (Box n) SU2) (A : Box n → Bool) : ℝ :=
  ∏ x, if A x then T.chance U x else 1 - T.chance U x

theorem prob_nonneg (U : Field (Box n) SU2) (A : Box n → Bool) :
    0 ≤ T.prob U A := by
  apply prod_nonneg
  intro x _
  split
  · exact (T.chance_mem U x).1
  · exact sub_nonneg.mpr (T.chance_mem U x).2

theorem total (U : Field (Box n) SU2) : ∑ A, T.prob U A = 1 := by
  unfold prob
  rw [← Fintype.prod_sum (fun x (b : Bool) => if b then T.chance U x else 1 - T.chance U x)]
  simp

theorem prob_continuous (A : Box n → Bool) : Continuous (fun U => T.prob U A) := by
  apply continuous_finsetProd
  intro x _
  split_ifs
  · exact T.chance_continuous _
  · exact continuous_const.sub (T.chance_continuous _)

theorem prob_gauge (U : Field (Box n) SU2) (g : Box n → SU2) (A : Box n → Bool) :
    T.prob (CenteredWords.gauge (unit n) g U) A = T.prob U A := by
  simp only [prob,chance,peak_gauge]

variable {T} {A : Box n → Bool} {U : Field (Box n) SU2}

theorem checked (hp : T.prob U A ≠ 0) (hx : A x = true) :
    T.θ/2 < peak U x ∧ ∀ y ∈ T.shell x, peak U y < T.ε := by
  have h : T.chance U x ≠ 0 := by
    intro he
    apply hp
    apply prod_eq_zero (mem_univ x)
    simp [hx,he]
  constructor
  · by_contra! h'
    exact h (by simp [chance,ramp_zero T.θ_pos h'])
  · intro y hy
    by_contra! h'
    apply h
    unfold chance
    rw [prod_eq_zero hy (by rw [ramp_one T.pos h',sub_self]), mul_zero]

theorem forced (hp : T.prob U A ≠ 0) (hx : T.θ ≤ peak U x)
    (hs : ∀ y ∈ T.shell x, peak U y ≤ T.ε/2) : A x = true := by
  have he : T.chance U x = 1 := by
    unfold chance
    rw [ramp_one T.θ_pos hx,one_mul]
    exact prod_eq_one fun y hy => by rw [ramp_zero T.pos (hs y hy),sub_zero]
  by_contra h'
  apply hp
  apply prod_eq_zero (mem_univ x)
  simp [h',he]

theorem cluster (hp : T.prob U A ≠ 0) (hx : A x = true) (hy : A y = true)
    (h : y ∈ box T.outer x) : y ∈ box T.inner x := by
  by_contra hn
  exact (not_lt.mpr (T.small.trans (checked hp hy).1.le))
    ((checked hp hx).2 y (mem_sdiff.mpr ⟨h,hn⟩))


/-- Only relative ranks inside the inner cube are used. -/
def chosen (T : Test) (rank : Box n ↪ ℕ) (A : Box n → Bool) : Finset (Box n) :=
  univ.filter fun x => A x ∧ ∀ y ∈ box T.inner x, A y → rank x ≤ rank y

variable {rank : Box n ↪ ℕ}

theorem mem_chosen : x ∈ T.chosen rank A ↔
    A x ∧ ∀ y ∈ box T.inner x, A y → rank x ≤ rank y := by simp [chosen]

theorem separated (hp : T.prob U A ≠ 0) (hx : x ∈ T.chosen rank A)
    (hy : y ∈ T.chosen rank A) (h : y ∈ box T.outer x) : x = y := by
  obtain ⟨ax,hx'⟩ := mem_chosen.mp hx
  obtain ⟨ay,hy'⟩ := mem_chosen.mp hy
  have hh := cluster hp ax ay h
  exact rank.injective (le_antisymm (hx' y hh ay) (hy' x (CoverBox.symm hh) ax))

theorem representative (rank : Box n ↪ ℕ) (hp : T.prob U A ≠ 0) (hx : A x = true) :
    ∃ y ∈ T.chosen rank A, y ∈ box T.inner x := by
  let s := (box T.inner x).filter (fun z => A z = true)
  have he : x ∈ s := mem_filter.mpr ⟨CoverBox.center _ _,hx⟩
  obtain ⟨y,hy,hmin⟩ := exists_min_image s rank ⟨x,he⟩
  obtain ⟨hy',ay⟩ := mem_filter.mp hy
  refine ⟨y,mem_chosen.mpr ⟨ay,?_⟩,hy'⟩
  intro z hz az
  have hw : T.inner + T.inner ≤ T.outer := by simpa [two_mul] using T.wide
  have hz' := cluster hp hx az (CoverBox.mono hw x (CoverBox.add hy' hz))
  exact hmin z (mem_filter.mpr ⟨hz',az⟩)

theorem repair_dichotomy (rank : Box n ↪ ℕ) (hp : T.prob U A ≠ 0)
    (hx : T.θ ≤ peak U x) :
    (∃ y ∈ T.chosen rank A, y ∈ box T.inner x) ∨ ∃ z ∈ T.shell x, T.ε/2 < peak U z := by
  by_cases hs : ∀ z ∈ T.shell x, peak U z ≤ T.ε/2
  · exact Or.inl (representative rank hp (forced hp hx hs))
  · push Not at hs
    exact Or.inr hs

theorem quiet (hp : T.prob U A ≠ 0) (ho : o ∈ T.chosen rank A)
    (hr : T.inner ≤ R) (hm : R < m) (hw : m ≤ T.outer) (hn : ∀ i, 2*m < n i) :
    Control gap (readBox o U) (outside (-(top m)) (top m) R) T.ε := by
  intro a i j ha _ _ _
  have hs : shift o a ∈ T.shell o := by
    refine mem_sdiff.mpr ⟨CoverBox.mono hw o (box_eq.mpr ⟨a,ha.1,rfl⟩),?_⟩
    intro h
    obtain ⟨b,hb,hb'⟩ := box_eq.mp (CoverBox.mono hr o h)
    have he := shift_inj hn o (block_mono hm.le hb) ha.1 hb'
    have h' : a ∈ block R := he ▸ hb
    obtain ⟨k,hk⟩ := ha.2
    have := abs_le.mp (mem_block.mp h' k)
    omega
  have he := (curve_le_peak U (shift o a) (i,false) (j,false)).trans
    ((checked hp (mem_chosen.mp ho).1).2 _ hs).le
  rw [← unit_rect] at he
  simpa [rect,run,CenteredWords.read,delta,lengthVec,readBox,shift_step] using he

end Test

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge
