import Mettapedia.Analysis.JetPullback
import Mettapedia.QuantumTheory.YangMills.MaxwellSmoothedGauge

/-!
# An affine approximation in a gauge centered at a marked site

Integrate on coordinate paths from the origin to the projection of
each vertex on a box. Inside the box the remaining link values are
strips of curls. Outside it the gauge difference along a link is
either zero or a single difference inside the box. In particular
one can use the same gauge on supports of arbitrary diameter.

The field may take values in an operator space. This allows a single
choice of linear gauge for all directions in a derivative estimate.
-/

noncomputable section
set_option autoImplicit false

open Finset

namespace Mettapedia.QuantumTheory.YangMills.MaxwellAffineGauge

open MaxwellSmoothedGauge (curvature D)

variable {E ι : Type*} [NormedAddCommGroup E]

private def primitive (f : ℤ → E) (k : ℤ) : E :=
  if 0 ≤ k then ∑ n ∈ range k.toNat, f n
  else -∑ n ∈ range (-k).toNat, f (-((n:ℤ)+1))

private theorem primitive_zero (f : ℤ → E) : primitive f 0 = 0 := by
  simp [primitive]

private theorem primitive_step (f : ℤ → E) (k : ℤ) :
    primitive f (k+1) - primitive f k = f k := by
  by_cases hk : 0 ≤ k
  · rw [primitive,ite_eq_left (by omega),primitive,ite_eq_left hk,
      show (k+1).toNat = k.toNat+1 by omega,sum_range_succ,Int.toNat_of_nonneg hk]
    abel
  by_cases he : k+1 = 0
  · rw [show k = -1 by omega]
    simp [primitive]
  rw [primitive,ite_eq_right (by omega),primitive,ite_eq_right hk,
    show (-k).toNat = (-(k+1)).toNat+1 by omega,sum_range_succ,
    show -(((-(k+1)).toNat : ℤ)+1) = k by omega]
  abel

private theorem telescoping {f : ℤ → E} {r : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ k : ℤ, |k| ≤ r → ‖f (k+1) - f k‖ ≤ a) (k : ℤ) (hk : |k| ≤ r) :
    ‖f k - f 0‖ ≤ (r:ℝ) * a := by
  have hkh := abs_le.mp hk
  have triangle (x y z : E) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (x-y) (y-z)
  have aux (n : ℕ) (hn : n ≤ r) :
      ‖f n - f 0‖ ≤ (n:ℝ) * a ∧ ‖f (-n) - f 0‖ ≤ (n:ℝ) * a := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := ih (by omega)
      have hp := h n (by rw [abs_le]; omega)
      have hm := h (-((n:ℤ)+1)) (by rw [abs_le]; omega)
      rw [show -((n:ℤ)+1)+1 = -n by omega,norm_sub_rev] at hm
      simp only [Nat.cast_succ,add_mul,one_mul,add_comm (_ * a) a]
      exact ⟨(triangle _ (f n) _).trans (add_le_add hp hh.1),
        (triangle _ (f (-n)) _).trans (add_le_add hm hh.2)⟩
  have hh := aux k.natAbs (by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show (k.natAbs:ℝ) ≤ (r:ℝ) by exact_mod_cast (show k.natAbs ≤ r by omega)) ha)
  by_cases h0 : 0 ≤ k
  · simpa only [show (k.natAbs:ℤ) = k by omega] using hh.1
  · simpa only [show -(k.natAbs:ℤ) = k by omega] using hh.2

abbrev Site (ι : Type*) := ι → ℤ

variable [DecidableEq ι]

def axis (i : ι) : Site ι := Pi.single i 1

def clear (x : Site ι) (i : ι) : Site ι := Function.update x i 0

def point (x : Site ι) (i : ι) (k : ℤ) := Function.update x i k

def Inside (x : Site ι) (r : ℕ) := ∀ i, |x i| ≤ r

variable (v : Site ι → ι → E)

/-- The first coordinate in the list is traversed last. -/
def path : List ι → Site ι → E
  | [], _ => 0
  | i :: l, x => path l (clear x i) + primitive (fun k => v (point x i k) i) (x i)

def localField (l : List ι) (x : Site ι) (μ : ι) :=
  v x μ - D axis (path v l) x μ

/-- Linear function of the displacement using just the curvature at the origin. -/
def affine : List ι → Site ι → ι → E
  | [], _, _ => 0
  | i :: l, x, μ => if μ = i then 0 else
      affine l (clear x i) μ - x i • curvature axis v 0 i μ

theorem affine_add (l : List ι) (x y : Site ι) (μ : ι) :
    affine v l (x+y) μ = affine v l x μ + affine v l y μ := by
  induction l generalizing x y with
  | nil => simp [affine]
  | cons i l ih =>
    have he : clear (x+y) i = clear x i + clear y i := by
      ext k
      by_cases h : k = i <;> simp [clear,h]
    by_cases h : μ = i
    · simp [affine,h]
    simp only [affine,ite_eq_right h,he,ih,Pi.add_apply,add_smul]
    abel

private theorem point_next (x : Site ι) (i : ι) (k : ℤ) :
    point x i (k+1) = point x i k + axis i := by
  ext j
  by_cases h : j = i <;> simp [h,point,axis]

theorem local_axis (l : List ι) (x : Site ι) (i : ι) :
    localField v (i :: l) x i = 0 := by
  have he : clear (x + axis i) i = clear x i := by
    ext j
    by_cases h : j = i <;> simp [h,clear,axis]
  have hp : ∀ k, point (x + axis i) i k = point x i k := by
    intro k
    ext j
    by_cases h : j = i <;> simp [h,point,axis]
  simp only [localField,D,path,he,hp,add_sub_add_left_eq_sub,Pi.add_apply,
    show axis i i = 1 by simp [axis],primitive_step]
  simp [point]

private theorem axial_step (l : List ι) (x : Site ι) (i μ : ι) :
    localField v (i :: l) (x+axis i) μ - localField v (i :: l) x μ =
      -curvature axis v x i μ := by
  have hu (z : Site ι) :
      path v (i :: l) (z+axis i) - path v (i :: l) z = v z i :=
    (sub_eq_zero.mp (local_axis v l z i)).symm
  unfold localField D curvature
  rw [add_right_comm x (axis i) (axis μ),← hu (x+axis μ),← hu x]
  abel

private theorem local_zero (l : List ι) (x : Site ι) {i μ : ι} (h : μ ≠ i) :
    localField v (i :: l) (clear x i) μ = localField v l (clear x i) μ := by
  have hp (z : Site ι) (hz : z i = 0) : path v (i :: l) z = path v l z := by
    rw [path,hz,primitive_zero,add_zero]
    simp [clear,← hz]
  rw [localField,D,hp _ (by simp [clear,axis,h.symm]),hp _ (by simp [clear])]
  rfl

variable {v} {K D₀ : ℝ} {r : ℕ}

private theorem estimate (l : List ι) (x : Site ι) (μ : ι) (hμ : μ ∈ l)
    (hx : Inside x r) (ha : 0 ≤ K) (f : List ι → Site ι → ι → E)
    (hz : ∀ i t y, f (i::t) y i = 0)
    (he : ∀ i t y, Inside y r → μ ≠ i →
      f (i::t) (clear y i) μ = f t (clear y i) μ)
    (hs : ∀ i t y, Inside y r → μ ≠ i →
      ‖f (i::t) (y+axis i) μ - f (i::t) y μ‖ ≤ K) :
    ‖f l x μ‖ ≤ l.length * (r:ℝ) * K := by
  induction l generalizing x with
  | nil => simp at hμ
  | cons i l ih =>
    rcases List.mem_cons.mp hμ with rfl | hm
    · rw [hz,norm_zero]
      positivity
    by_cases h : μ = i
    · subst μ
      rw [hz,norm_zero]
      positivity
    have hu (k : ℤ) (hk : |k| ≤ r) : Inside (point x i k) r := by
      intro j
      by_cases hj : j = i
      · simpa [point,hj] using hk
      · simpa [point,hj] using hx j
    have ht := telescoping (f := fun k => f (i::l) (point x i k) μ)
      ha (fun k hk => by rw [point_next]; exact hs _ _ _ (hu _ hk) h) (x i) (hx i)
    simp only [point,Function.update_eq_self] at ht
    have hh := ih (clear x i) hm (hu 0 (by simp))
    rw [← he i l x hx h] at hh
    refine le_trans (norm_le_norm_sub_add (f (i::l) x μ) (f (i::l) (clear x i) μ)) ?_
    refine le_trans (add_le_add ht hh) ?_
    rw [List.length_cons,Nat.cast_succ]
    exact le_of_eq (by ring)

private theorem affine_step (v : Site ι → ι → E) (l : List ι) (x : Site ι)
    {μ i : ι} (h : μ ≠ i) :
    affine v (i::l) (x+axis i) μ - affine v (i::l) x μ =
      -curvature axis v 0 i μ := by
  have he : clear (x + axis i) i = clear x i := by
    ext j
    by_cases hj : j = i <;> simp [hj,clear,axis]
  simp only [affine,ite_eq_right h,he,Pi.add_apply,show axis i i = 1 by simp [axis],
    add_smul,one_zsmul]
  abel

private theorem affine_zero (v : Site ι → ι → E) (l : List ι) (x : Site ι)
    {μ i : ι} (h : μ ≠ i) :
    affine v (i::l) (clear x i) μ = affine v l (clear x i) μ := by
  simp [affine,h,clear]

theorem local_bound (l : List ι) {x : Site ι} {μ : ι} (hμ : μ ∈ l)
    (hx : Inside x r) (ha : 0 ≤ K)
    (hv : ∀ y, Inside y r → ∀ i, ‖curvature axis v y i μ‖ ≤ K) :
    ‖localField v l x μ‖ ≤ l.length * (r:ℝ) * K :=
  estimate l x μ hμ hx ha (localField v) (fun i t y => local_axis v t y i)
    (fun _ t y _ h => local_zero v t y h)
    (fun i t y hy _ => by rw [axial_step,norm_neg]; exact hv y hy i)

theorem affine_bound (l : List ι) {x : Site ι} {μ : ι} (hμ : μ ∈ l)
    (hx : Inside x r) (ha : 0 ≤ K)
    (hv : ∀ i, ‖curvature axis v 0 i μ‖ ≤ K) :
    ‖affine v l x μ‖ ≤ l.length * (r:ℝ) * K :=
  estimate l x μ hμ hx ha (affine v) (by intros; simp [affine])
    (fun _ t y _ h => affine_zero v t y h)
    (fun i t y _ h => by rw [affine_step v t y h,norm_neg]; exact hv i)

/-- The oscillation of curvature controls the error, with one power
of the radius and no count of the volume. -/
theorem local_error (l : List ι) {x : Site ι} {μ : ι} (hμ : μ ∈ l)
    (hx : Inside x r) (ha : 0 ≤ D₀)
    (hv : ∀ y, Inside y r → ∀ i,
      ‖curvature axis v y i μ - curvature axis v 0 i μ‖ ≤ D₀) :
    ‖localField v l x μ - affine v l x μ‖ ≤ l.length * (r:ℝ) * D₀ := by
  refine estimate l x μ hμ hx ha (fun t y i => localField v t y i - affine v t y i)
    (by intros; simp [local_axis,affine])
    (fun i t y _ h => by rw [local_zero v t y h,affine_zero v t y h]) ?_
  intro i t y hy h
  rw [sub_sub_sub_comm,axial_step,affine_step v t y h,neg_sub_neg,norm_sub_rev]
  exact hv y hy i

def clip (b : ℕ) (x : Site ι) : Site ι := fun i => min b (max (-(b:ℤ)) (x i))

def gauge (v : Site ι → ι → E) (l : List ι) (b : ℕ) : Site ι → E :=
  path v l ∘ clip b

def field (v : Site ι → ι → E) (l : List ι) (b : ℕ) (x : Site ι) (μ : ι) :=
  v x μ - D axis (gauge v l b) x μ

omit [DecidableEq ι] in
theorem clip_inside (b : ℕ) (x : Site ι) : Inside (clip b x) b := by
  intro i
  unfold clip
  rw [abs_le]
  omega

omit [DecidableEq ι] in
theorem clip_id {x : Site ι} (h : Inside x r) : clip r x = x := by
  ext i
  have := abs_le.mp (h i)
  unfold clip
  rw [max_eq_right this.1,min_eq_right this.2]

theorem clip_link (b : ℕ) (x : Site ι) (μ : ι) :
    clip b (x+axis μ) = clip b x ∨
    clip b (x+axis μ) = clip b x + axis μ := by
  have h : clip b (x+axis μ) μ = clip b x μ ∨
      clip b (x+axis μ) μ = clip b x μ + 1 := by
    simp [clip,axis]
    omega
  rcases h with h | h
  · left
    ext i
    by_cases hi : i = μ
    · subst i; exact h
    · simp [clip,axis,hi]
  · right
    ext i
    by_cases hi : i = μ
    · subst i
      simpa [axis] using h
    · simp [clip,axis,hi]

theorem field_eq {l : List ι} {b : ℕ} {x : Site ι} {μ : ι}
    (hx : Inside x r) (hr : r < b) :
    field v l b x μ = localField v l x μ := by
  have h : Inside (x + axis μ) b := by
    intro i
    have := hx i
    by_cases he : i = μ
    · subst i; have hu := abs_le.mp this; simp [axis,abs_le]; omega
    · simpa [axis,he] using (this.trans (show (r:ℤ) ≤ b by omega))
  have h' : Inside x b := fun i => (hx i).trans (by exact_mod_cast hr.le)
  simp only [field,localField,D,gauge,Function.comp_apply,clip_id h,clip_id h']

/-- For block side b one can take U of order b⁻³ up to logarithms.
The large-distance hypothesis allows quadratic growth of the input.
Only links and curls on the indicated boxes enter the estimate. -/
theorem weighted {U : ℝ} (hU : 0 ≤ U) {b : ℕ} (l : List ι) {x : Site ι}
    {μ : ι} (hμ : μ ∈ l) (hx : Inside x r)
    (hu : ∀ (s : ℕ) y, Inside y s → ‖v y μ‖ ≤ ((b:ℝ) + s)^2 * U)
    (hk : ∀ y, Inside y b → ∀ i, ‖curvature axis v y i μ‖ ≤ (b:ℝ) * U)
    (hd : r < b → ∀ y, Inside y r → ∀ i,
      ‖curvature axis v y i μ - curvature axis v 0 i μ‖ ≤ (r:ℝ) * U) :
    ‖field v l b x μ - affine v l x μ‖ ≤ (8 + 2*l.length) * (r:ℝ)^2 * U := by
  rcases lt_or_ge r b with hr|hr
  · rw [field_eq hx hr]
    refine le_trans (local_error l hμ hx (by positivity) (hd hr)) ?_
    have he : 0 ≤ (8 + (l.length:ℝ)) * (r:ℝ)^2 * U := by positivity
    linarith only [he]
  have hbr : (b:ℝ) ≤ r := by exact_mod_cast hr
  have ha := affine_bound l hμ hx (by positivity) (hk 0 (by intro i; simp))
  have hg : ‖D axis (gauge v l b) x μ‖ ≤
      ((b:ℝ) + b)^2 * U + l.length * (b:ℝ) * (b * U) := by
    have hh := local_bound l hμ (clip_inside b x) (by positivity) hk
    unfold D gauge
    simp only [Function.comp_apply]
    rcases clip_link b x μ with he|he
    · rw [he,sub_self,norm_zero]
      positivity
    rw [he]
    change ‖D axis (path v l) (clip b x) μ‖ ≤ _
    have hi : D axis (path v l) (clip b x) μ =
        v (clip b x) μ - localField v l (clip b x) μ := by simp [localField]
    rw [hi]
    exact (norm_sub_le ..).trans (add_le_add (hu _ _ (clip_inside _ _)) hh)
  rw [field]
  refine (norm_sub_le ..).trans ((add_le_add
    ((norm_sub_le ..).trans (add_le_add (hu r x hx) hg)) ha).trans ?_)
  have he : (b:ℝ) + r ≤ r + (r:ℝ) := add_le_add_left hbr _
  have he' : (b:ℝ) + b ≤ r + (r:ℝ) := add_le_add hbr hbr
  have hh : (b:ℝ)^2 ≤ (r:ℝ)^2 := by gcongr
  have ha' : (r:ℝ) * b ≤ (r:ℝ)^2 := by rw [sq]; gcongr
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 2) hU,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he' 2) hU,
    mul_le_mul_of_nonneg_right hh (show 0 ≤ l.length * U by positivity),
    mul_le_mul_of_nonneg_right ha' (show 0 ≤ l.length * U by positivity)]

section Pullback

open ContinuousLinearMap

variable {F α : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace ℝ E] [Fintype α]

/-- Divide the argument at each marked link by the square of its
distance weight. The resulting product uses the ordinary supremum norm. -/
def patch (x : α → Site ι) (μ : α → ι) (r : α → ℕ)
    (w : Site ι → ι → (F →L[ℝ] E)) : F →L[ℝ] (α → E) :=
  ContinuousLinearMap.pi fun a => ((1+(r a:ℝ))^2)⁻¹ • w (x a) (μ a)

omit [DecidableEq ι] in
theorem patch_estimate {x : α → Site ι} {μ : α → ι} {r : α → ℕ}
    {w : Site ι → ι → (F →L[ℝ] E)} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ a, ‖w (x a) (μ a)‖ ≤ (1+(r a:ℝ))^2 * L) :
    ‖patch x μ r w‖ ≤ L := by
  refine opNorm_le_bound _ hL fun z => (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  intro a
  change ‖((1+(r a:ℝ))^2)⁻¹ • w (x a) (μ a) z‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity)]
  simpa only [mul_assoc] using (w (x a) (μ a)).le_of_opNorm_le (h a) z

variable {x : α → Site ι} {μ : α → ι} {radii : α → ℕ}
    {w : Site ι → ι → (F →L[ℝ] E)} {b : ℕ} {l : List ι}

/-- The two constants may have different sizes. For example K can be
of order b⁻² and U of order b⁻³ times a power of log b. -/
theorem patch_bounds {U : ℝ} (hU : 0 ≤ U) (hK : 0 ≤ K) (hK' : K ≤ b * U)
    (hμ : ∀ a, μ a ∈ l) (hx : ∀ a, Inside (x a) (radii a))
    (hu : ∀ a (s : ℕ) y, Inside y s → ‖w y (μ a)‖ ≤ ((b:ℝ) + s)^2 * U)
    (hk : ∀ a y, Inside y b → ∀ i, ‖curvature axis w y i (μ a)‖ ≤ K)
    (hd : ∀ a, radii a < b → ∀ y, Inside y (radii a) → ∀ i,
      ‖curvature axis w y i (μ a) - curvature axis w 0 i (μ a)‖ ≤ (radii a:ℝ) * U) :
    ‖patch x μ radii (affine w l)‖ ≤ l.length * K ∧
    ‖patch x μ radii (field w l b) - patch x μ radii (affine w l)‖ ≤
      (8 + 2*l.length) * U := by
  constructor
  · apply patch_estimate (by positivity)
    intro a
    refine le_trans (affine_bound l (hμ a) (hx a) hK (hk a 0 (by intro i; simp))) ?_
    have hr : (radii a:ℝ) ≤ (1+(radii a:ℝ))^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ l.length*K by positivity)]
  · have he : patch x μ radii (field w l b) - patch x μ radii (affine w l) =
        patch x μ radii (fun y i => field w l b y i - affine w l y i) := by
      ext z a
      simp [patch,smul_sub]
    rw [he]
    apply patch_estimate (by positivity)
    intro a
    refine le_trans (weighted hU l (hμ a) (hx a) (hu a)
      (fun y hy i => (hk a y hy i).trans hK') (hd a)) ?_
    rw [mul_comm (8 + _), mul_assoc]
    gcongr
    linarith


/-- Local composition through fifth order with an error in the first
variation of the input. All tensor norms are operator norms. The
marked sites and their number are unrestricted. -/
theorem response {U C L δ η : ℝ} (hU : 0 ≤ U) (hK : 0 ≤ K) (hK' : K ≤ b * U)
    (hμ : ∀ a, μ a ∈ l) (hx : ∀ a, Inside (x a) (radii a))
    (hu : ∀ a (s : ℕ) y, Inside y s → ‖w y (μ a)‖ ≤ ((b:ℝ) + s)^2 * U)
    (hk : ∀ a y, Inside y b → ∀ i, ‖curvature axis w y i (μ a)‖ ≤ K)
    (hd : ∀ a, radii a < b → ∀ y, Inside y (radii a) → ∀ i,
      ‖curvature axis w y i (μ a) - curvature axis w 0 i (μ a)‖ ≤ (radii a:ℝ) * U)
    {f : (α → E) → ℝ} {g : F → (α → E)} {s : Set F}
    (hs : Convex ℝ s) (h0 : (0:F) ∈ s) (hr : ∀ z ∈ s, ‖z‖ ≤ 1)
    (hf : ContDiff ℝ 5 f) (hg : ContDiff ℝ 5 g)
    (hf0 : f 0 = 0) (hf1 : fderiv ℝ f 0 = 0)
    (hf2 : ∀ y z, fderiv ℝ (fderiv ℝ f) 0 (patch x μ radii (affine w l) y)
      (patch x μ radii (affine w l) z) = 0)
    (hc : 0 ≤ C) (hL : L ≤ 1) (ha : l.length * K ≤ L)
    (hδ : ‖g 0‖ ≤ δ) (he : ‖fderiv ℝ g 0 - patch x μ radii (field w l b)‖ ≤ η)
    (hb : ∀ z ∈ segment ℝ (0:α → E) (g 0), ∀ k : ℕ, k ≤ 3 →
      ‖iteratedFDeriv ℝ k f z‖ ≤ C)
    (hf' : ∀ z ∈ s, ∀ k : ℕ, k ≤ 5 → ‖iteratedFDeriv ℝ k f (g z)‖ ≤ C)
    (hg' : ∀ z ∈ s, ∀ k : ℕ, 1 ≤ k → k ≤ 5 → ‖iteratedFDeriv ℝ k g z‖ ≤ L^k)
    {z : F} (hz : z ∈ s) {k : ℕ} (hj : k ≤ 5) :
    ‖iteratedFDeriv ℝ k (f ∘ g) z‖ ≤ C * ((if k < 2 then 4 else 2*L^2)*δ +
      2*L*(η + (8 + 2*l.length) * U) + 120 * L^3) := by
  obtain ⟨hl,hm⟩ := patch_bounds hU hK hK' hμ hx hu hk hd
  have he' : ‖fderiv ℝ g 0 - patch x μ radii (affine w l)‖ ≤
      η + (8 + 2*l.length) * U := by
    refine le_trans ?_ (add_le_add he hm)
    simpa only [sub_add_sub_cancel] using norm_add_le
      (fderiv ℝ g 0 - patch x μ radii (field w l b))
      (patch x μ radii (field w l b) - patch x μ radii (affine w l))
  have hh := Mettapedia.Analysis.JetPullback.pullback _ hs h0 hr (n := 5) (by decide)
    hf hg hf0 hf1 hf2 hc hL (hl.trans ha) hδ he' hb hf' hg' hz hj
  rw [show (Nat.factorial 5:ℝ) = 120 by norm_num [Nat.factorial]] at hh
  exact hh

end Pullback

end Mettapedia.QuantumTheory.YangMills.MaxwellAffineGauge
