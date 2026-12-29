import Mettapedia.QuantumTheory.YangMills.RepairSelection

/-!
# Centered Haar integration after a local repair

Only the input of the block prediction is changed. The probability of
each selection, the input density and the fine marks use the original
links. Each choice of ordering gives an exactly normalized continuous
kernel and coincides with ordinary integration on the regular sector.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge

open CenteredConnectors CenteredWords SU2CenteredBlock CenteredTileBound
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas
open CoverBox (box)

variable {n : Axis → ℕ} {o : Box n} {m R : ℕ} {S : Finset (Box n)}

/-- Read each selected cube on the original input. For separated centers
at most one selected cube contains the base of a given link. -/
def replaceAt (m R : ℕ) (S : Finset (Box n)) (U : Field (Box n) SU2) :
    Field (Box n) SU2 :=
  fun l => if h : ∃ o ∈ S, l.1 ∈ box m o then torusRepair m R h.choose U l else U l

theorem replaceAt_gauge (hm : R < m) (S : Finset (Box n)) (U : Field (Box n) SU2)
    (g : Box n → SU2) :
    replaceAt m R S (CenteredWords.gauge (unit n) g U) =
      CenteredWords.gauge (unit n) g (replaceAt m R S U) := by
  funext l
  by_cases h : ∃ o ∈ S, l.1 ∈ box m o
  · have hh := congrFun (torusRepair_gauge hm h.choose U g) l
    simpa only [CenteredWords.gauge,replaceAt,dite_eq_left h] using hh
  · simp only [CenteredWords.gauge,replaceAt,dite_eq_right h]

theorem replaceAt_continuous (m R : ℕ) (S : Finset (Box n)) :
    Continuous (replaceAt m R S) := by
  apply continuous_pi
  intro l
  unfold replaceAt
  split_ifs with h
  · have hc := (continuous_apply l).comp (torusRepair_continuous m R h.choose)
    exact hc
  · exact continuous_apply _

theorem replaceAt_eq (hn : ∀ i, 2*m < n i) (U : Field (Box n) SU2) (l : Box n × Axis)
    (hx : ∀ o ∈ S, l.1 ∉ box R o ∧ l.1 + unit n l.2 ∉ box R o) :
    replaceAt m R S U l = U l := by
  unfold replaceAt
  split_ifs with h
  · obtain ⟨hl,hr⟩ := hx h.choose h.choose_spec.1
    exact torusRepair_eq hn U hl hr
  · rfl

namespace Test

variable [∀ i, NeZero (n i)] {T : Test} {A : Box n → Bool} {U : Field (Box n) SU2}
  {rank : Box n ↪ ℕ}

theorem agrees (hp : T.prob U A ≠ 0) (ho : o ∈ T.chosen rank A)
    (hw : 2*m ≤ T.outer) {l : Box n × Axis} (hl : l.1 ∈ box m o) :
    replaceAt m R (T.chosen rank A) U l = torusRepair m R o U l := by
  have he : ∃ o ∈ T.chosen rank A, l.1 ∈ box m o := ⟨o,ho,hl⟩
  have h := CoverBox.add hl (CoverBox.symm he.choose_spec.2)
  rw [← two_mul] at h
  have hc := separated hp ho he.choose_spec.1 (CoverBox.mono hw _ h)
  rw [replaceAt,dite_eq_left he,← hc]

theorem selected_control (hp : T.prob U A ≠ 0) (ho : o ∈ T.chosen rank A)
    (hr : T.inner ≤ R) (hm : R < m) (hw : 2*m ≤ T.outer) (hn : ∀ i, 2*m < n i) :
    Control gap (readBox o (replaceAt m R (T.chosen rank A) U))
      (block m) (4 * (treeCost m * T.ε)) := by
  have hc := torusRepair_control chord T.pos.le hm hn
    (quiet hp ho hr hm (by omega) hn)
  have he (z : Site) (i : Axis) (hz : z ∈ block m) :
      readBox o (replaceAt m R (T.chosen rank A) U) (z,i) =
        readBox o (torusRepair m R o U) (z,i) :=
    agrees hp ho hw (l := (shift o z,i)) (box_eq.mpr ⟨z,hz,rfl⟩)
  intro x i j hx hi hj hij
  rw [he x i hx,he _ j hi,he x j hx,he _ i hj]
  exact hc x i j hx hi hj hij

/-- Either one replacement controls a whole lifted box around a nearby
center, or the original shell has a definite curvature witness. -/
theorem clear_or_witness (rank : Box n ↪ ℕ) (hp : T.prob U A ≠ 0)
    (hr : T.inner ≤ R) (hm : R < m) (hw : 2*m ≤ T.outer) (hn : ∀ i, 2*m < n i)
    {x : Box n} (hx : T.θ ≤ peak U x) :
    (∃ o ∈ box T.inner x, Control gap
      (readBox o (replaceAt m R (T.chosen rank A) U)) (block m) (4 * (treeCost m * T.ε))) ∨
      ∃ z ∈ T.shell x, T.ε/2 < peak U z := by
  rcases repair_dichotomy rank hp hx with ⟨o,ho,h⟩|h
  · exact Or.inl ⟨o,h,selected_control hp ho hr hm hw hn⟩
  · exact Or.inr h


variable {X : Type} [AddCommGroup X] [Fintype X]
    (T : Test) (rank : Box n ↪ ℕ) (m R : ℕ) (B : Block X (Box n)) (s : ℝ)

/-- The mixture is taken before taking the logarithm. -/
def density : C(Field X SU2 × Field (Box n) SU2, ℝ) :=
  ⟨fun p => ∑ A, T.prob p.2 A * B.density s (p.1,replaceAt m R (T.chosen rank A) p.2), by
    apply continuous_finsetSum
    intro A _
    exact ((T.prob_continuous A).comp continuous_snd).mul
      ((B.density s).continuous.comp
        (continuous_fst.prodMk ((replaceAt_continuous m R _).comp continuous_snd)))⟩

theorem density_pos (p : Field X SU2 × Field (Box n) SU2) :
    0 < T.density rank m R B s p := by
  obtain ⟨A,ha,hA⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ A, T.prob p.2 A) ≠ 0 from
    (T.total p.2).trans_ne one_ne_zero)
  exact sum_pos' (fun a _ => mul_nonneg (T.prob_nonneg p.2 a) (B.density_pos s _).le)
    ⟨A,ha,mul_pos (lt_of_le_of_ne (T.prob_nonneg p.2 A) (Ne.symm hA)) (B.density_pos s _)⟩

theorem normalized (U : Field (Box n) SU2) :
    (∫ V, T.density rank m R B s (V,U)) = 1 := by
  change (∫ V, ∑ A, T.prob U A * B.density s (V,replaceAt m R (T.chosen rank A) U)) = 1
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul,B.normalized,mul_one]
    exact T.total U
  · intro A _
    exact CompactTransferGap.IntegralKernel.integrable_continuous_fun _
      (continuous_const.mul ((B.density s).continuous.comp (continuous_id.prodMk continuous_const)))

def kernel :
    WilsonKernelTransport.Kernel (X := Field (Box n) SU2) (volume : Measure (Field X SU2)) where
  density := T.density rank m R B s
  positive := T.density_pos rank m R B s
  normalized := T.normalized rank m R B s

theorem density_gauge (hm : R < m) (hf : B.fine = unit n) (g : Box n → SU2)
    (U : Field (Box n) SU2) (V : Field X SU2) :
    T.density rank m R B s (CenteredWords.gauge B.coarse (g ∘ B.anchor) V,
      CenteredWords.gauge (unit n) g U) = T.density rank m R B s (V,U) := by
  refine sum_congr rfl fun A _ => ?_
  dsimp only
  rw [prob_gauge,replaceAt_gauge hm,← hf,B.density_gauge]

theorem density_regular (hU : ∀ x, peak U x ≤ T.θ/2) (V : Field X SU2) :
    T.density rank m R B s (V,U) = B.density s (V,U) := by
  calc
    _ = ∑ A, T.prob U A * B.density s (V,U) := by
      refine sum_congr rfl fun A _ => ?_
      dsimp only
      by_cases hp : T.prob U A = 0
      · rw [hp,zero_mul,zero_mul]
      have he : T.chosen rank A = ∅ := by
        apply eq_empty_of_forall_notMem
        exact fun x hx => (not_lt.mpr (hU x)) (checked hp (mem_chosen.mp hx).1).1
      rw [he,show replaceAt m R ∅ U = U by funext l; simp [replaceAt]]
    _ = _ := by rw [← sum_mul,T.total,one_mul]

end Test

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge
