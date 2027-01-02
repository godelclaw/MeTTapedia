import Mettapedia.QuantumTheory.YangMills.HistoryChessboard

/-!
# Reflection estimates on nested grids

A reflected parent experiment can be split into differently
marked children. The placement on the original fine lattice
agrees exactly with the reflected placement on the finer grid.
The resulting comparison charges the full repetition bound
once per leaf, independently of the depth of subdivision.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.WilsonReflectionPositivity.Chessboard

open Mettapedia.QuantumTheory.YangMills.WilsonReflectionPositivity.Lattice

namespace Grid

abbrev count (n : ℕ) := 2*n+1+3

/-- An orientation is chosen for every cell by alternately reflecting
in the intervening site planes. Lengths are measured on the fine grid. -/
def axis (L i : ℕ) (x : ℤ) : ℤ :=
  if i%2 = 0 then i*L + x else ((i:ℤ)+1)*L - x

variable {m n d k : ℕ}

def joinAxis (h : count m * k = count n) :
    ZMod (count m) × Fin k ≃ ZMod (count n) :=
  ((Equiv.prodCongr (ZMod.finEquiv (count m)).symm.toEquiv (Equiv.refl _)).trans
    (Equiv.prodCongrRight fun i : Fin (count m) =>
      if i.val%2 = 0 then Equiv.refl _ else Fin.revPerm)).trans
      (finProdFinEquiv.trans ((finCongr h).trans (ZMod.finEquiv _).toEquiv))

theorem joinAxis_val (h : count m * k = count n) (i : ZMod (count m)) (j : Fin k) :
    (joinAxis h (i,j)).val = (if i.val%2 = 0 then j.val else k-(j.val+1)) + k*i.val := by
  change (finCongr h (finProdFinEquiv (i, (if i.val%2 = 0 then Equiv.refl (Fin k)
    else Fin.revPerm) j))).val = _
  rw [finCongr_apply,Fin.val_cast,finProdFinEquiv_apply_val]
  split <;> simp [Fin.revPerm,Fin.val_rev] <;> exact Or.inl rfl

theorem axis_join (h : count m * k = count n) (L : ℕ)
    (i : ZMod (count m)) (j : Fin k) (x : ℤ) :
    axis L (joinAxis h (i,j)).val x = axis (k*L) i.val (axis L j.val x) := by
  rw [joinAxis_val]
  by_cases hi : i.val%2 = 0
  · have hp : (j.val + k*i.val)%2 = j.val%2 := by
      rw [Nat.add_mod,Nat.mul_mod,hi]; simp
    simp only [axis,hp,hi,ite_true]
    split <;> push_cast <;> ring
  · let z := k-(j.val+1) + k*i.val
    have hz : z+j.val+1 = k*(i.val+1) := by
      dsimp [z]
      rw [Nat.mul_add,Nat.mul_one]
      omega
    have hz' : (z:ℤ)+j.val+1 = (k:ℤ)*(i.val+1) := by exact_mod_cast hz
    have hh : (i.val+1)%2 = 0 := by omega
    have hp : (z+j.val+1)%2 = 0 := by rw [hz,Nat.mul_mod,hh];simp
    rw [ite_eq_right hi]
    change axis L z x = _
    have hz'' : (z:ℤ) = (k:ℤ)*(i.val+1)-j.val-1 := by linarith only [hz']
    by_cases hj : j.val%2 = 0
    · simp only [axis, ite_eq_right hi, ite_eq_left hj, ite_eq_right (by omega : ¬z%2 = 0), hz'']
      push_cast; ring
    · simp only [axis, ite_eq_right hi, ite_eq_right hj, ite_eq_left (by omega : z%2 = 0), hz'']
      push_cast; ring

abbrev Box (d : ℕ) := Fin (d+1) → ℤ
abbrev Child (d k : ℕ) := Fin (d+1) → Fin k

def tile (L : ℕ) (x : Site d n) (z : Box d) : Box d := fun a => axis L (x a).val (z a)
def subtile (L : ℕ) (x : Child d k) (z : Box d) : Box d := fun a => axis L (x a).val (z a)

def join (h : count m * k = count n) : Site d m × Child d k ≃ Site d n where
  toFun p a := joinAxis h (p.1 a,p.2 a)
  invFun x := (fun a => ((joinAxis h).symm (x a)).1, fun a => ((joinAxis h).symm (x a)).2)
  left_inv p := by simp
  right_inv x := by ext a; simp

theorem tile_join (h : count m * k = count n) (L : ℕ) (x : Site d m) (y : Child d k) :
    tile L (join h (x,y)) = tile (k*L) x ∘ subtile L y := by
  funext z a
  exact axis_join h L (x a) (y a) (z a)

/-- A local test evaluated on the fine field in a specified frame. -/
abbrev Test (d : ℕ) (Ω : Type*) := (Box d → Box d) → Ω → ℝ

variable {Ω : Type*}

def assemble (L : ℕ) (f : Child d k → Test d Ω) : Test d Ω :=
  fun frame ω => ∏ y, f y (frame ∘ subtile L y) ω

def joint (L : ℕ) (f : Site d n → Test d Ω) (ω : Ω) : ℝ :=
  ∏ x, f x (tile L x) ω

/-- Replication followed by subdivision places exactly the same tests
as replication directly at the finer grid, before taking expectations. -/
theorem refine_joint (h : count m * k = count n) (L : ℕ)
    (f : Child d k → Test d Ω) :
    joint (k*L) (fun _ : Site d m => assemble L f) =
      joint L (fun x : Site d n => f (((join h).symm x).2)) := by
  funext ω
  unfold joint
  rw [← (join h (d := d)).prod_comp
    (fun x => f (((join h).symm x).2) (tile L x) ω),Fintype.prod_prod_type]
  simp only [Equiv.symm_apply_apply,tile_join,assemble,Function.comp_def]

/-- Reflection hypotheses are imposed only on the tilings used.
The functional can in particular be expectation of a product of
local conditional probabilities under the initial measure. -/
structure Reflects (P : (Ω → ℝ) → ℝ) (n L : ℕ)
    (f : Site d n → Test d Ω) : Prop where
  nonneg : ∀ σ : Site d n → Site d n, 0 ≤ P (joint L (f ∘ σ))
  fold : ∀ (i : Fin (d+1)) (a : ZMod (count n)) (σ : Site d n → Site d n),
    P (joint L (f ∘ σ)) ^ 2 ≤
      P (joint L (f ∘ copy (Cell.reflection i a) (Cell.half i a) true σ)) *
        P (joint L (f ∘ copy (Cell.reflection i a) (Cell.half i a) false σ))

variable {P : (Ω → ℝ) → ℝ} {L : ℕ}

/-- Only full repetition of the same experiment is compared with a price. -/
def Repeated (P : (Ω → ℝ) → ℝ) (n L : ℕ) (f : Test d Ω) (z : ℝ) : Prop :=
  P (joint L (fun _ : Site d n => f)) ≤ Real.exp (Fintype.card (Site d n) * z)

theorem one_grid {f : Site d n → Test d Ω} (hr : Reflects P n L f)
    {z : Site d n → ℝ} (hz : ∀ x, Repeated P n L (f x) (z x)) :
    P (joint L f) ≤ Real.exp (∑ x, z x) := by
  rw [Real.exp_sum]
  have hc : ∀ y : Site d n, P (joint L (fun _ : Site d n => f y)) ≤
      Real.exp (z y) ^ Fintype.card (Site d n) := by
    intro y
    rw [← Real.exp_nat_mul]
    exact hz y
  exact mixed_bound (fun σ => P (joint L (f ∘ σ))) (fun x => Real.exp (z x))
    hr.nonneg (fun _ => Real.exp_pos _) hc hr.fold id

theorem combine (h : count m * k = count n) {f : Child d k → Test d Ω}
    (hr : Reflects P n L (fun x => f (((join h).symm x).2)))
    {z : Child d k → ℝ} (hz : ∀ y, Repeated P n L (f y) (z y)) :
    Repeated P m (k*L) (assemble L f) (∑ y, z y) := by
  have hc := one_grid hr (z := fun x => z (((join h).symm x).2)) (fun _ => hz _)
  rw [← (join h (d := d)).sum_comp (fun x => z (((join h).symm x).2)),
    Fintype.sum_prod_type] at hc
  simp only [Equiv.symm_apply_apply,sum_const,card_univ,nsmul_eq_mul] at hc
  unfold Repeated
  rw [refine_joint h]
  exact hc

/-- A terminal tile need only pay for one orientation class of its
disseminated images. A neutral tile can take γ = 0. -/
def Sparse (P : (Ω → ℝ) → ℝ) (n L : ℕ) (f : Test d Ω) (γ : ℝ) : Prop :=
  0 ≤ γ ∧ (∀ x : Site d n, ∀ ω, f (tile L x) ω ∈ Set.Icc (0:ℝ) 1) ∧
  ∃ S : Finset (Site d n), Fintype.card (Site d n) ≤ 2^(d+1) * S.card ∧
    P (fun ω => ∏ x ∈ S, f (tile L x) ω) ≤ Real.exp (-(S.card:ℝ)*γ)

/-- Partition the reference box into cubes recursively, with arbitrary
integer factors and potentially different stopping depths. -/
inductive Partition (P : (Ω → ℝ) → ℝ) : ℕ → ℕ → Test d Ω → ℝ → Prop where
  | leaf {n L : ℕ} {f : Test d Ω} {γ : ℝ} (test : Sparse P n L f γ) : Partition P n L f γ
  | split {m n k L : ℕ} (h : count m * k = count n)
      (f : Child d k → Test d Ω) (γ : Child d k → ℝ)
      (hr : Reflects P n L (fun x => f (((join h).symm x).2)))
      (children : ∀ i, Partition P n L (f i) (γ i)) :
      Partition P m (k*L) (assemble L f) (∑ i, γ i)

theorem Partition.bound {f : Test d Ω} {γ : ℝ} (t : Partition P n L f γ)
    (hP : Monotone P) : Repeated P n L f (-γ / 2^(d+1)) := by
  induction t with
  | @leaf n L f γ test =>
    obtain ⟨hg,hf,S,hc,hs⟩ := test
    have hh : joint L (fun _ : Site d n => f) ≤ (fun ω => ∏ x ∈ S, f (tile L x) ω) :=
      fun ω => prod_le_prod_of_subset_of_le_one₀ (subset_univ _)
        (fun i _ => (hf i ω).1) (fun i _ _ => (hf i ω).2)
    apply (hP hh).trans
    apply hs.trans
    rw [Real.exp_le_exp,← mul_div_assoc,le_div_iff₀ (by positivity)]
    have hc' : (Fintype.card (Site d n):ℝ) ≤ 2^(d+1) * (S.card:ℝ) := by exact_mod_cast hc
    linarith only [mul_le_mul_of_nonneg_right hc' hg]
  | split h f γ hr _ ih =>
    rw [← sum_neg_distrib,sum_div]
    exact combine h hr ih

theorem nested {f : Site d n → Test d Ω} {γ : Site d n → ℝ}
    (ht : ∀ i, Partition P n L (f i) (γ i))
    (hr : Reflects P n L f) (hP : Monotone P) :
    P (joint L f) ≤ Real.exp (-(∑ i, γ i) / 2^(d+1)) := by
  rw [← sum_neg_distrib,sum_div]
  exact one_grid hr (fun i => (ht i).bound hP)

open MeasureTheory

variable [MeasurableSpace Ω]

/-- Monotone extension of expectation, agreeing on all probability tests.
Clipping also defines the functional on arbitrary unbounded inputs. -/
def read (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  (∫⁻ ω, ENNReal.ofReal (min 1 (f ω)) ∂μ).toReal

theorem read_mono (μ : Measure Ω) [IsFiniteMeasure μ] : Monotone (read μ) := by
  intro f g h
  apply ENNReal.toReal_mono
  · have hh : (∫⁻ ω, ENNReal.ofReal (min 1 (g ω)) ∂μ) ≤
        ∫⁻ _ : Ω, ENNReal.ofReal 1 ∂μ :=
      lintegral_mono (fun _ => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    exact ne_top_of_le_ne_top (by simp) hh
  · exact lintegral_mono (fun ω => ENNReal.ofReal_le_ofReal (min_le_min_left _ (h ω)))

theorem read_eq (μ : Measure Ω) {f : Ω → ℝ} (hf : Measurable f)
    (hu : ∀ ω, f ω ∈ Set.Icc (0:ℝ) 1) : read μ f = ∫ ω, f ω ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun ω => (hu ω).1))
    hf.aestronglyMeasurable]
  simp only [read,min_eq_right (hu _).2]

/-- Pick one common translation for all resolutions. A test need only
fit for half the translations counted with multiplicity. -/
theorem translate {I T : Type*} [Fintype I] [Fintype T] [Nonempty T]
    (good : I → T → Bool) (γ : I → ℝ) (hg : ∀ i, 0 ≤ γ i)
    (hf : ∀ i, Fintype.card T ≤ 2 * (univ.filter (fun t => good i t)).card) :
    ∃ t, ∑ i, γ i ≤ 2 * ∑ i, if good i t then γ i else 0 := by
  by_contra! h
  have hh := sum_lt_sum_of_nonempty univ_nonempty (fun t _ => h t)
  rw [← mul_sum,sum_comm,sum_const,card_univ,nsmul_eq_mul,mul_sum,mul_sum] at hh
  refine (not_le.mpr hh) (sum_le_sum (fun i _ => ?_))
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hc : (Fintype.card T:ℝ) ≤ 2 * ((univ.filter (fun t => good i t)).card:ℝ) :=
    by exact_mod_cast hf i
  linarith only [mul_le_mul_of_nonneg_right hc (hg i)]

end Grid
end Mettapedia.QuantumTheory.YangMills.WilsonReflectionPositivity.Chessboard
