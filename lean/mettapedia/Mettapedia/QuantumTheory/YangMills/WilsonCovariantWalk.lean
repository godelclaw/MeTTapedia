import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHaarFrames
import Mettapedia.Analysis.CovariantDeterminant

/-!
# Curvature in a regulated SU(2) lattice determinant

Closed walks have nonnegative trace deficits. Keeping square walks gives an
explicit local contribution for every lattice field. In the adjoint
representation central plaquettes are invisible. The real form of the
fundamental representation detects the entire Wilson action.
-/

noncomputable section
set_option autoImplicit false

open scoped RealInnerProductSpace Quaternion
open Matrix Finset Mettapedia.Analysis.CovariantDeterminant

namespace Mettapedia.QuantumTheory.YangMills.WilsonCovariantWalk

open StrongCouplingCrossing SU2WilsonAveragedHaarFrames SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonAveragedKernel

abbrev Fiber (d : ℕ) := EuclideanSpace ℝ (Fin d)

structure Rep (d : ℕ) where
  act : SU2 → Fiber d ≃ₗᵢ[ℝ] Fiber d
  mul : ∀ a b x, act (a*b) x = act a (act b x)
  one : ∀ x, act 1 x = x

variable {d n : ℕ}

def adj : Rep 3 where
  act := adjointEquiv
  mul a b x := by
    apply Function.LeftInverse.injective (show Function.LeftInverse vectorL imaginary from
      vectorL_imaginary)
    simp only [imaginary_adjointEquiv, frame_apply, _root_.mul_inv_rev, quaternion_mul, mul_assoc]
  one x := by
    apply Function.LeftInverse.injective (show Function.LeftInverse vectorL imaginary from
      vectorL_imaginary)
    simp only [imaginary_adjointEquiv, frame_apply, inv_one, quaternion_one, one_mul, mul_one]

def quatBasis : OrthonormalBasis (Fin 4) ℝ ℍ :=
  (stdOrthonormalBasis ℝ ℍ).reindex (finCongr Quaternion.finrank_eq_four)

def fund : Rep 4 where
  act U := (quatBasis.repr.symm.trans (quaternionLeft U)).trans quatBasis.repr
  mul a b x := by simp [mul_assoc]
  one x := by simp

variable (ρ : Rep d)

def entry (a : SU2) (i j : Fin d) : ℝ :=
  ρ.act a (EuclideanSpace.single j 1) i

def deficit (a : SU2) : ℝ := d - ∑ i, entry ρ a i i

lemma fund_deficit (a : SU2) :
    deficit fund a = 4 * (1 - (quaternion a).re) := by
  have he (i : Fin 4) : entry fund a i i = (quaternion a).re := by
    change quatBasis.repr (quaternionLeft a (quatBasis.repr.symm
      (EuclideanSpace.single i 1))) i = _
    rw [quatBasis.repr_symm_single, OrthonormalBasis.repr_apply_apply, real_inner_comm,
      quaternionLeft_apply, Quaternion.inner_def, mul_assoc, Quaternion.self_mul_star,
      Quaternion.normSq_eq_norm_mul_self, quatBasis.orthonormal.1 i]
    simp
  unfold deficit
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

lemma adj_deficit (a : SU2) :
    deficit adj a = 4 * (1 - (quaternion a).re ^ 2) := by
  have h : quaternion a⁻¹ = star (quaternion a) := by
    apply mul_left_cancel₀ (show quaternion a ≠ 0 from norm_ne_zero_iff.mp
      (by rw [norm_quaternion]; norm_num))
    rw [← quaternion_mul, mul_inv_cancel, quaternion_one, Quaternion.self_mul_star,
      normSq_quaternion, Quaternion.coe_one]
  have hs := normSq_quaternion a
  rw [Quaternion.normSq_def'] at hs
  have hx (i : Fin 3) : entry adj a i i =
      vectorL (quaternion a * imaginary (EuclideanSpace.single i 1) *
        star (quaternion a)) i := by
    change adjointEquiv a _ i = _
    rw [← h, ← frame_apply, ← imaginary_adjointEquiv, vectorL_imaginary]
  have hi (x : Fiber 3) : (imaginary x).imI = x 2 := rfl
  have hj (x : Fiber 3) : (imaginary x).imJ = x 1 := rfl
  have hk (x : Fiber 3) : (imaginary x).imK = x 0 := rfl
  have vi (q : ℍ) : (vectorL q) 2 = q.imI := rfl
  have vj (q : ℍ) : (vectorL q) 1 = q.imJ := rfl
  have vk (q : ℍ) : (vectorL q) 0 = q.imK := rfl
  simp only [deficit, hx, Fin.sum_univ_three, vi, vj, vk, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_mul, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_star, hi, hj, hk, imaginary_re]
  simp
  nlinarith only [hs]

lemma entry_inv (a : SU2) (i j : Fin d) : entry ρ a⁻¹ i j = entry ρ a j i := by
  have h := (ρ.act a).inner_map_map (ρ.act a⁻¹ (EuclideanSpace.single j 1))
    (EuclideanSpace.single i 1)
  rw [← ρ.mul, mul_inv_cancel, ρ.one, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right] at h
  simpa [entry] using h.symm

lemma entry_apply (a : SU2) (i : Fin d) (v : Fiber d) :
    ∑ j, entry ρ a i j * v j = ρ.act a v i := by
  have hv : ∑ j, v j • EuclideanSpace.single j (1 : ℝ) = v := by
    ext k
    simp [Pi.single_apply]
  conv_rhs => rw [← hv, map_sum]
  simp [entry, mul_comm]

section Steps

variable {X : Type} [DecidableEq X] [Fintype X]

def shift (f : X → X) : Matrix X X ℝ :=
  of fun x y => if y = f x then 1 else 0

def hop (f : X → X) (a : X → SU2) : Matrix (X × Fin d) (X × Fin d) ℝ :=
  of fun x y => if y.1 = f x.1 then entry ρ (a x.1) x.2 y.2 else 0

lemma shift_mul (f g : X → X) :
    shift f * shift g = shift (fun x => g (f x)) := by
  ext x y
  rw [Matrix.mul_apply, sum_eq_single (f x)]
  · simp [shift]
  · intro j _ hj
    simp [shift, hj]
  · simp

lemma hop_mul (f g : X → X) (a b : X → SU2) :
    hop ρ f a * hop ρ g b = hop ρ (fun x => g (f x)) (fun x => a x * b (f x)) := by
  ext ⟨x,i⟩ ⟨y,j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, hop, of_apply, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true]
  by_cases h : y = g (f x)
  · simp only [h, ite_true]
    exact (entry_apply ρ (a x) i (ρ.act (b (f x)) (EuclideanSpace.single j 1))).trans
      (congrArg (fun v : Fiber d => v i) (ρ.mul (a x) (b (f x)) _).symm)
  · simp [h]

lemma hop_apply (f : X → X) (a : X → SU2) (v : X × Fin d → ℝ) (x : X) (i : Fin d) :
    (hop ρ f a *ᵥ v) (x,i) =
      ρ.act (a x) (WithLp.toLp 2 fun j => v (f x,j)) i := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, hop, of_apply, ite_mul,
    zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true]
  exact entry_apply ρ (a x) i (WithLp.toLp 2 fun j => v (f x,j))

lemma hop_dom (f : X → X) (a : X → SU2) : Dominated (hop ρ f a) (shift f) := by
  intro v x
  have he : (WithLp.toLp 2 (fun i => (hop ρ f a *ᵥ v) (x,i)) : Fiber d) =
      ρ.act (a x) (WithLp.toLp 2 fun j => v (f x,j)) := by
    ext i
    exact hop_apply ρ f a v x i
  rw [lengths, he, LinearIsometryEquiv.norm_map]
  simp [mulVec, dotProduct, shift, ite_mul, lengths]

end Steps

abbrev Dir := Fin 4 × Bool

def next (s : Dir) (x : Site 4 n) : Site 4 n :=
  if s.2 then x + step s.1 else x - step s.1

def factor (U : Link 4 n → SU2) (s : Dir) (x : Site 4 n) : SU2 :=
  if s.2 then U (x,s.1) else (U (x - step s.1,s.1))⁻¹

def S (n : ℕ) (s : Dir) : Matrix (Site 4 n) (Site 4 n) ℝ := shift (next s)

def T (U : Link 4 n → SU2) (s : Dir) :
    Matrix (Site 4 n × Fin d) (Site 4 n × Fin d) ℝ :=
  hop ρ (next s) (factor U s)

def flip : Dir ≃ Dir where
  toFun s := (s.1,!s.2)
  invFun s := (s.1,!s.2)
  left_inv s := by simp
  right_inv s := by simp

lemma step_flip (s : Dir) (x y : Site 4 n) : y = next (flip s) x ↔ x = next s y := by
  rcases s with ⟨i,_|_⟩ <;> simp [flip, next, eq_sub_iff_add_eq,
    eq_comm]

lemma factor_flip (U : Link 4 n → SU2) (s : Dir) (y : Site 4 n) :
    factor U (flip s) (next s y) = (factor U s y)⁻¹ := by
  rcases s with ⟨i,_|_⟩ <;> simp [flip, factor, next]

lemma shift_hermitian (n : ℕ) : (∑ s, S n s).IsHermitian := by
  apply IsHermitian.ext
  intro x y
  simp only [Matrix.sum_apply, star_trivial]
  exact Fintype.sum_equiv flip _ _ (fun s => by simp [S, shift, step_flip])

lemma hop_hermitian (U : Link 4 n → SU2) : (∑ s, T ρ U s).IsHermitian := by
  apply IsHermitian.ext
  rintro ⟨x,i⟩ ⟨y,j⟩
  simp only [Matrix.sum_apply, star_trivial]
  apply Fintype.sum_equiv flip
  intro s
  simp only [T, hop, of_apply, step_flip]
  by_cases h : x = next s y
  · subst x
    simp [factor_flip, entry_inv]
  · simp [h]

lemma dom_sum (U : Link 4 n → SU2) :
    Dominated (∑ s, T ρ U s) (∑ s, S n s) := by
  intro v x
  have he : (WithLp.toLp 2 (fun i => ((∑ s, T ρ U s) *ᵥ v) (x,i)) : Fiber d) =
      ∑ s, (WithLp.toLp 2 (fun i => (T ρ U s *ᵥ v) (x,i)) : Fiber d) := by
    ext i
    simp [Matrix.sum_mulVec]
  rw [lengths, he, Matrix.sum_mulVec, Finset.sum_apply]
  exact (norm_sum_le _ _).trans (sum_le_sum fun s _ =>
    hop_dom ρ (next s) (factor U s) v x)

lemma step_nonneg (s : Dir) (x y : Site 4 n) : 0 ≤ S n s x y := by
  simp [S, shift]
  split <;> norm_num

lemma row_sum (x : Site 4 n) : ∑ y, (∑ s, S n s) x y = 8 := by
  simp only [Matrix.sum_apply]
  rw [sum_comm]
  simp [S, shift, Dir]

abbrev Word := Dir × Dir × Dir × Dir

def steps {ι : Type} [Fintype ι] (A : Dir → Matrix ι ι ℝ) (w : Word) : Matrix ι ι ℝ :=
  A w.1 * A w.2.1 * A w.2.2.1 * A w.2.2.2

theorem fourth {ι : Type} [Fintype ι] [DecidableEq ι] (A : Dir → Matrix ι ι ℝ) :
    ((∑ s, A s) ^ 4).trace = ∑ w, (steps A w).trace := by
  rw [pow_succ _ 3, pow_succ _ 2, pow_succ _ 1, pow_one]
  let e : Word ≃ Word := {
    toFun w := (w.2.2.2,w.2.2.1,w.2.1,w.1)
    invFun w := (w.2.2.2,w.2.2.1,w.2.1,w.1)
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [← Equiv.sum_comp e (fun w => (steps A w).trace)]
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Fintype.sum_prod_type, steps,
    Word, e, Equiv.coe_fn_mk]

variable (U : Link 4 n → SU2)

def loss (w : Word) : ℝ := d * (steps (S n) w).trace - (steps (T ρ U) w).trace

lemma loss_nonneg (w : Word) : 0 ≤ loss ρ U w := by
  have hd : Dominated (steps (T ρ U) w) (steps (S n) w) := by
    simp only [steps, T, S, hop_mul, shift_mul]
    exact hop_dom _ _ _
  simpa only [loss, sub_nonneg, Fintype.card_fin] using hd.trace_le

def square (p : Plane 4) : Word :=
  ((p.1.1,true), (p.1.2,true), (p.1.1,false), (p.1.2,false))

theorem square_inj : Function.Injective square := by
  intro p q h
  exact Subtype.ext (Prod.ext (congrArg (fun w : Word => w.1.1) h)
    (congrArg (fun w : Word => w.2.1.1) h))

def loop (p : Plaquette 4 n) := holonomy (U ∘ linkAt p)

lemma square_loss (p : Plane 4) :
    loss ρ U (square p) = ∑ x, deficit ρ (loop U (x,p)) := by
  have hh (x : Site 4 n) : x + step p.1.1 + step p.1.2 - step p.1.1 =
      x + step p.1.2 := by abel
  simp only [loss, steps, square, T, S, hop_mul, shift_mul, next, factor, Bool.false_eq_true,
    ite_true, ite_false, hh, add_sub_cancel_right]
  simp only [trace, diag_apply, Fintype.sum_prod_type, hop, shift, of_apply, ite_true,
    Finset.mul_sum, mul_one, ← sum_sub_distrib]
  rfl

def rotate (w : Word) : Word := (w.2.1, w.2.2.1, w.2.2.2, w.1)

def reverse (w : Word) : Word := (flip w.2.2.2, flip w.2.2.1, flip w.2.1, flip w.1)

lemma loss_rotate (w : Word) : loss ρ U (rotate w) = loss ρ U w := by
  have h {ι : Type} [Fintype ι] (A : Dir → Matrix ι ι ℝ) :
      (steps A (rotate w)).trace = (steps A w).trace := by
    simp only [steps, rotate]
    rw [trace_mul_comm, mul_assoc, mul_assoc, mul_assoc]
  simp only [loss, h]

lemma loss_reverse (w : Word) : loss ρ U (reverse w) = loss ρ U w := by
  have h {ι : Type} [Fintype ι] (A : Dir → Matrix ι ι ℝ)
      (ha : ∀ s, A (flip s) = (A s)ᵀ) : (steps A (reverse w)).trace = (steps A w).trace := by
    rw [← trace_transpose (steps A w)]
    simp only [steps, reverse, ha, transpose_mul, mul_assoc]
  have hs (s : Dir) : S n (flip s) = (S n s)ᵀ := by
    ext x y
    simp [S, shift, step_flip]
  have ht (s : Dir) : T ρ U (flip s) = (T ρ U s)ᵀ := by
    ext ⟨x,i⟩ ⟨y,j⟩
    simp only [T, hop, of_apply, transpose_apply, step_flip]
    by_cases h : x = next s y
    · subst x
      simp [factor_flip, entry_inv]
    · simp [h]
  rw [loss, loss, h _ hs, h _ ht]

def rooted (p : Plane 4) (b : Bool) (k : Fin 4) : Word :=
  rotate^[k.val] (if b then square p else reverse (square p))

lemma loss_rooted (p : Plane 4) (b : Bool) (k : Fin 4) :
    loss ρ U (rooted p b k) = loss ρ U (square p) := by
  have h (i : ℕ) (w : Word) : loss ρ U (rotate^[i] w) = loss ρ U w := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', loss_rotate, ih]
  rw [rooted, h]
  cases b <;> simp [loss_reverse]

lemma rooted_inj : Function.Injective
    (fun p : Plane 4 × Bool × Fin 4 => rooted p.1 p.2.1 p.2.2) := by
  let slot (w : Word) : Fin 4 :=
    if w.1.2 then (if w.2.1.2 then 0 else 1) else (if w.2.1.2 then 3 else 2)
  have he (p : Plane 4) (b : Bool) (k : Fin 4) : slot (rooted p b k) = k := by
    fin_cases k <;> cases b <;> rfl
  have hr : Function.Injective rotate := by
    intro w z h
    exact congrArg (fun w : Word => (w.2.2.2, w.1, w.2.1, w.2.2.1)) h
  rintro ⟨p,b,k⟩ ⟨q,c,l⟩ h
  change rooted p b k = rooted q c l at h
  have hk : k = l := by rw [← he p b k, ← he q c l, h]
  subst l
  have h' := (hr.iterate k.val) h
  have hx := congrArg (fun w : Word => w.1.1) h'
  have hy := congrArg (fun w : Word => w.2.1.1) h'
  cases b <;> cases c
  · have hp : p = q := Subtype.ext (Prod.ext hy hx)
    rw [hp]
  · have h₁ : p.1.2 = q.1.1 := hx
    have h₂ : p.1.1 = q.1.2 := hy
    exact absurd p.2 (by rw [h₁, h₂]; exact not_lt.mpr q.2.le)
  · have h₁ : p.1.1 = q.1.2 := hx
    have h₂ : p.1.2 = q.1.1 := hy
    exact absurd p.2 (by rw [h₁, h₂]; exact not_lt.mpr q.2.le)
  · exact congrArg (fun p : Plane 4 => (p,true,k)) (square_inj h')

lemma squares_le :
    8 * ∑ p, deficit ρ (loop U p) ≤
      d * ((∑ s, S n s)^4).trace - ((∑ s, T ρ U s)^4).trace := by
  let f (z : Plane 4 × Bool × Fin 4) := rooted z.1 z.2.1 z.2.2
  have hh : ∑ w ∈ univ.image f, loss ρ U w ≤ ∑ w, loss ρ U w :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => loss_nonneg ρ U w)
  rw [sum_image (show Set.InjOn f (↑(univ : Finset (Plane 4 × Bool × Fin 4))) from fun a _ b _ h => @rooted_inj a b h)] at hh
  rw [fourth, fourth, Finset.mul_sum (a := (d:ℝ)), ← sum_sub_distrib]
  refine Eq.trans_le ?_ hh
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [Fintype.sum_prod_type, f, loss_rooted, square_loss, sum_const, card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Finset.mul_sum]
  push_cast
  ring_nf

/-- Log determinant of the regulated covariant Laplacian relative to the free one. -/
def logRatio (κ : ℝ) :=
  Real.log ((8+κ) • 1 - ∑ s, T ρ U s).det -
    d * Real.log ((8+κ) • 1 - ∑ s, S n s).det

theorem squares_bound {κ : ℝ} (hκ : 0 < κ) :
    2 / (8+κ)^4 * ∑ p, deficit ρ (loop U p) ≤ logRatio ρ U κ := by
  have hp (x y : Site 4 n) : 0 ≤ (∑ s, S n s) x y := by
    rw [Matrix.sum_apply]
    exact sum_nonneg fun s _ => step_nonneg s x y
  have hr (x : Site 4 n) : ∑ y, (∑ s, S n s) x y < 8+κ := by
    rw [row_sum]
    exact lt_add_of_pos_right _ hκ
  have hl := length_le (dom_sum ρ U) hp (by positivity : 0 < 8+κ) hr
    (shift_hermitian n) (hop_hermitian ρ U) 3
  rw [Fintype.card_fin] at hl
  refine le_trans ?_ hl
  have h := mul_le_mul_of_nonneg_left (squares_le ρ U)
    (show 0 ≤ (8+κ)⁻¹ ^ 4 / 4 by positivity)
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, inv_pow] at h ⊢
  convert h using 1 <;> ring

/-- All Wilson plaquettes, including those near the nontrivial central element. -/
theorem wilson_bound {κ : ℝ} (hκ : 0 < κ) :
    8 / (8+κ)^4 * SU2WilsonAssembly.ScaleTwo.totalAction n U ≤ logRatio fund U κ := by
  have h := squares_bound fund U hκ
  simp only [fund_deficit, ← Finset.mul_sum] at h
  rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply]
  simp only [SU2WilsonBlockIntegration.Thermal.potential_eq, scalar_eq_quaternion_re]
  convert h using 1
  unfold loop
  simp only [Function.comp_def]
  ring

/-- The adjoint estimate vanishes on both central values. -/
theorem adjoint_bound {κ : ℝ} (hκ : 0 < κ) :
    8 / (8+κ)^4 * ∑ p, (1 - (quaternion (loop U p)).re ^ 2) ≤ logRatio adj U κ := by
  have h := squares_bound adj U hκ
  simp only [adj_deficit, ← Finset.mul_sum] at h
  convert h using 1
  ring

end Mettapedia.QuantumTheory.YangMills.WilsonCovariantWalk
