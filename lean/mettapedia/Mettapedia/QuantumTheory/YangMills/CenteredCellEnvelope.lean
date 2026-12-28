import Mettapedia.QuantumTheory.YangMills.CenteredCellPrecision
import Mettapedia.QuantumTheory.YangMills.CenteredSectionHistory

/-!
# Local control of linear sources on centered Wilson histories

A source on one eliminated link should use only nearby plaquettes and
noise. The positive maps here control these dependencies and their
multiplicities. They act on arbitrary nonnegative envelopes, so they
can be applied separately to ordinary values and to excesses above a
threshold. There is no assumption on a retained field or on the
lengths of the unnormalized means.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge

open CenteredConnectors CenteredWords CenteredTileBound
open SU2WilsonBlockPilot (SU2)

namespace Envelope

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k : ℕ}

def pool (k : ℕ) {n : Axis → ℕ} [∀ i, NeZero (n i)]
    (f : Box (dilate k n) → ℝ) (x : Box n) := ∑ z ∈ tile k, f (point k n x z)

def around (f : Box n → ℝ) (x : Box n) := ∑ i, (f x + f (x + unit n i))

def links (k : ℕ) (f : Box (dilate k n) → ℝ) (w : Box n → ℝ) (x : Box n) :=
  (1 + linkPrice k) * around (pool (n := n) k f + w) x

def faces (k : ℕ) (f : Box (dilate k n) → ℝ) (w : Box n → ℝ) (x : Box n) :=
  3 * around (links k f w) x

variable {f : Box (dilate k n) → ℝ} {w : Box n → ℝ}
  {U : Field (Box (dilate k n)) SU2} {V : Field (Box n) SU2}
  {r : Box n → Rank}

omit [∀ i, NeZero (n i)] in
theorem around_pair (hw : 0 ≤ w) (x : Box n) (i : Axis) :
    w x + w (x + unit n i) ≤ around w x :=
  single_le_sum (f := fun j => w x + w (x + unit n j))
    (fun _ _ => add_nonneg (hw _) (hw _)) (mem_univ i)

omit [∀ i, NeZero (n i)] in
theorem around_self (hw : 0 ≤ w) (x : Box n) : w x ≤ around w x :=
  (le_add_of_nonneg_right (hw _)).trans (around_pair hw x 0)

omit [∀ i, NeZero (n i)] in
theorem around_nn (hw : 0 ≤ w) : 0 ≤ around w := fun x => (hw x).trans (around_self hw x)

theorem pool_nn (hf : 0 ≤ f) : 0 ≤ pool (n := n) k f :=
  fun _ => sum_nonneg fun _ _ => hf _

theorem pool_le (hf : 0 ≤ f) (x : Box n) {z : Site} (hz : z ∈ tile k) :
    f (point k n x z) ≤ pool (n := n) k f x :=
  single_le_sum (f := fun a => f (point k n x a)) (fun _ _ => hf _) hz

theorem links_nn (hf : 0 ≤ f) (hw : 0 ≤ w) : 0 ≤ links k f w := by
  intro x
  exact mul_nonneg (by unfold linkPrice; positivity)
    (around_nn (add_nonneg (pool_nn (n := n) (k := k) hf) hw) x)

theorem faces_nn (hf : 0 ≤ f) (hw : 0 ≤ w) : 0 ≤ faces k f w := by
  intro x
  exact mul_nonneg (by norm_num) (around_nn (links_nn hf hw) x)

theorem link (h : Rooted k r U) (hf : 0 ≤ f) (hw : 0 ≤ w)
    (hu : ∀ x i j, front U x i j ≤ f x)
    (hv : ∀ x i, noise (rectangle k n) U V x i ≤ w x)
    (x : Box n) {z : Site} (hz : z ∈ tile k) (i : Axis) :
    gap (U (point k n x z,i)) (copy k V (point k n x z,i)) ≤ links k f w x := by
  let d := pool (n := n) k f + w
  have hp := pool_nn (n := n) (k := k) hf
  have hd : 0 ≤ d := add_nonneg hp hw
  have hc : Control k U d := fun y a ha p q _ =>
    (hu _ p q).trans ((pool_le hf y ha).trans (le_add_of_nonneg_right (hw y)))
  rw [copy_point V x hz]
  refine (h.recover hc hd V x hz i).trans ?_
  rw [links,add_mul,one_mul]
  exact add_le_add ((hv x i).trans ((le_add_of_nonneg_left (hp x)).trans (around_self hd x)))
    (mul_le_mul_of_nonneg_left (around_pair hd x i) (by unfold linkPrice; positivity))

theorem face (h : Rooted k r U) (hf : 0 ≤ f) (hw : 0 ≤ w)
    (hu : ∀ x i j, front U x i j ≤ f x)
    (hv : ∀ x i, noise (rectangle k n) U V x i ≤ w x)
    (x : Box n) (i j : Axis) : front V x i j ≤ faces k f w x := by
  let z : Site := fun _ => k
  have hz : z ∈ tile k := mem_tile.mpr fun _ => by simp [z]
  let y := point k n x z
  let b := links k f w
  have hb : 0 ≤ b := links_nn hf hw
  have he (a c : Axis) :
      gap (U (y,a)) (copy k V (y,a)) +
      gap (U (y + unit _ a,c)) (copy k V (y + unit _ a,c)) ≤ around b x := by
    unfold y
    rw [next_cell x z a rfl]
    exact (add_le_add (link h hf hw hu hv x hz a)
      (link h hf hw hu hv _ (seam_mem hz a) c)).trans (around_pair hb x a)
  have hc : front U y i j ≤ around b x := by
    let d := pool (n := n) k f + w
    have hp : f y ≤ d x := (pool_le hf x hz).trans (le_add_of_nonneg_right (hw x))
    have hd : 0 ≤ d := add_nonneg (pool_nn (n := n) (k := k) hf) hw
    refine (hu y i j).trans (hp.trans ((around_self hd x).trans (le_trans ?_ (around_self hb x))))
    exact le_mul_of_one_le_left (around_nn hd x) (le_add_of_nonneg_right (by unfold linkPrice; positivity))
  have ha := face_change U (copy k V) y i j
  have hy : front (copy k V) y i j = front V x i j :=
    (copy_front V x hz i j).trans (ite_eq_left ⟨rfl,rfl⟩)
  rw [hy] at ha
  exact ha.trans ((add_le_add hc (add_le_add (he i j) (he j i))).trans_eq
    (by change _ = 3 * around b x; ring))

theorem links_total (f : Box (dilate k n) → ℝ) (w : Box n → ℝ) :
    ∑ x, links k f w x = (1 + linkPrice k) * (8 * ((∑ x, f x) + ∑ x, w x)) := by
  unfold links around
  rw [← mul_sum, shifted_sum]
  simp only [Pi.add_apply, sum_add_distrib, pool, cells]

theorem faces_total (f : Box (dilate k n) → ℝ) (w : Box n → ℝ) :
    ∑ x, faces k f w x = 24 * ∑ x, links k f w x := by
  unfold faces around
  rw [← mul_sum, shifted_sum]
  ring

def capacity (k : ℕ) : ℝ := (1 + linkPrice k) * ((2*(k:ℝ)+1)^4 + 1)

def price (k : ℕ) : ℝ := 3072 * capacity k

theorem capacity_nn (k : ℕ) : 0 ≤ capacity k := by
  unfold capacity linkPrice
  positivity

theorem price_ge (k : ℕ) : 1 ≤ price k := by
  unfold price capacity linkPrice
  nlinarith [show 0 ≤ (2*(k:ℝ)+1)^4 by positivity, show 0 ≤ 96*(k:ℝ)^2 + 20*k by positivity]

theorem links_shift (f : Box (dilate k n) → ℝ) (w : Box n → ℝ) (t : ℝ) (x : Box n) :
    links k (fun y => t + f y) (fun y => t + w y) x =
      8 * capacity k * t + links k f w x := by
  have he (y : Box n) :
      pool (n := n) k (fun z => t + f z) y = (2*(k:ℝ)+1)^4 * t + pool (n := n) k f y := by
    simp only [pool, sum_add_distrib, sum_const, nsmul_eq_mul, tile_card]
    push_cast
    rfl
  unfold links around
  simp only [Pi.add_apply,he,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Axis,
    Fintype.card_fin,capacity]
  push_cast
  ring

theorem faces_shift (f : Box (dilate k n) → ℝ) (w : Box n → ℝ) (t : ℝ) (x : Box n) :
    faces k (fun y => t + f y) (fun y => t + w y) x =
      192 * capacity k * t + faces k f w x := by
  unfold faces around
  simp only [links_shift,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Axis,Fintype.card_fin]
  push_cast
  ring

def high (V : Field (Box n) SU2) (t : ℝ) (x : Box n) :=
  ∑ i, ∑ j, excess t (front V x i j)

def draw (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2) (t : ℝ) (x : Box n) :=
  ∑ i, excess t (noise (rectangle k n) U V x i)

def loss (V R : Field (Box n) SU2) (t : ℝ) :=
  ∑ x, ∑ i, excess t (gap (V (x,i)) (R (x,i)))

theorem ex_nn (t u : ℝ) : 0 ≤ excess t u := le_max_right _ _

omit [∀ i, NeZero (n i)] in
theorem high_nn (V : Field (Box n) SU2) (t : ℝ) : 0 ≤ high V t :=
  fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ex_nn _ _

omit [∀ i, NeZero (n i)] in
theorem draw_nn (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2) (t : ℝ) :
    0 ≤ draw U V t := fun _ => sum_nonneg fun _ _ => ex_nn _ _

theorem loss_nn (V R : Field (Box n) SU2) (t : ℝ) : 0 ≤ loss V R t :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => ex_nn _ _

omit [∀ i, NeZero (n i)] in
theorem front_le (V : Field (Box n) SU2) (t : ℝ) (x : Box n) (i j : Axis) :
    front V x i j ≤ t + high V t x := by
  refine sub_le_iff_le_add'.mp ((le_max_left _ (0:ℝ)).trans ?_)
  exact (single_le_sum (f := fun a => excess t (front V x i a)) (fun _ _ => ex_nn _ _)
    (mem_univ j)).trans (single_le_sum (f := fun b => ∑ a, excess t (front V x b a))
    (fun _ _ => sum_nonneg fun _ _ => ex_nn _ _) (mem_univ i))

omit [∀ i, NeZero (n i)] in
theorem noise_le (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)
    (t : ℝ) (x : Box n) (i : Axis) : noise (rectangle k n) U V x i ≤ t + draw U V t x := by
  refine sub_le_iff_le_add'.mp ((le_max_left _ (0:ℝ)).trans ?_)
  exact single_le_sum (f := fun a => excess t (noise (rectangle k n) U V x a))
    (fun _ _ => ex_nn _ _) (mem_univ i)

theorem link_excess (h : Rooted k r U) (V : Field (Box n) SU2) {t : ℝ} (ht : 0 ≤ t)
    (x : Box n) {z : Site} (hz : z ∈ tile k) (i : Axis) :
    excess (price k * t) (gap (U (point k n x z,i)) (copy k V (point k n x z,i))) ≤
      links k (high U t) (draw U V t) x := by
  have hh := high_nn U t
  have hd := draw_nn U V t
  refine max_le (sub_le_iff_le_add'.mpr ?_) (links_nn hh hd x)
  refine (link h (fun y => add_nonneg ht (hh y)) (fun y => add_nonneg ht (hd y))
    (front_le U t) (noise_le U V t) x hz i).trans ?_
  rw [links_shift]
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (8:ℝ) ≤ 3072) (capacity_nn k)) ht) _

theorem face_excess (h : Rooted k r U) (V : Field (Box n) SU2) {t : ℝ} (ht : 0 ≤ t)
    (x : Box n) (i j : Axis) :
    excess (price k * t) (front V x i j) ≤ faces k (high U t) (draw U V t) x := by
  have hh := high_nn U t
  have hd := draw_nn U V t
  refine max_le (sub_le_iff_le_add'.mpr ?_) (faces_nn hh hd x)
  refine (face h (fun y => add_nonneg ht (hh y)) (fun y => add_nonneg ht (hd y))
    (front_le U t) (noise_le U V t) x i j).trans ?_
  rw [faces_shift]
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (192:ℝ) ≤ 3072) (capacity_nn k)) ht) _

/-- All exceptional link displacements and all outgoing curvatures can
be charged simultaneously. The same constant works for every threshold
and every torus. -/
theorem step (h : Rooted k r U) (V : Field (Box n) SU2) {t : ℝ} (ht : 0 ≤ t) :
    loss U (copy k V) (price k * t) + ∑ x, high V (price k * t) x ≤
      price k * ((∑ x, high U t x) + ∑ x, draw U V t x) := by
  let l := links k (high U t) (draw U V t)
  let d := faces k (high U t) (draw U V t)
  have hl : loss U (copy k V) (price k * t) ≤
      (2*(k:ℝ)+1)^4 * (4 * ∑ x, l x) := by
    rw [loss, ← cells k, mul_sum, mul_sum]
    refine sum_le_sum fun x _ => ?_
    refine le_trans (sum_le_sum fun z hz => sum_le_sum fun i _ =>
      link_excess h V ht x hz i) ?_
    simp only [sum_const,card_univ,Axis,Fintype.card_fin,nsmul_eq_mul,tile_card]
    push_cast
    exact le_rfl
  have hf : (∑ x, high V (price k * t) x) ≤ 16 * ∑ x, d x := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ =>
      face_excess h V ht x i j) ?_
    simp only [sum_const,card_univ,Axis,Fintype.card_fin,nsmul_eq_mul,d]
    push_cast
    exact le_of_eq (by ring)
  refine (add_le_add hl hf).trans ?_
  unfold d l
  rw [faces_total, links_total, price, capacity]
  have hw : 0 ≤ (∑ x, high U t x) + ∑ x, draw U V t x :=
    add_nonneg (sum_nonneg fun x _ => high_nn U t x) (sum_nonneg fun x _ => draw_nn U V t x)
  have : 0 ≤ 3040 * (2*(k:ℝ)+1)^4 * (1 + linkPrice k) *
      ((∑ x, high U t x) + ∑ x, draw U V t x) :=
    mul_nonneg (by unfold linkPrice; positivity) hw
  linarith only [this]

theorem ex_anti {t u : ℝ} (h : t ≤ u) (v : ℝ) : excess u v ≤ excess t v :=
  max_le_max (sub_le_sub_left h _) le_rfl

theorem loss_anti (V R : Field (Box n) SU2) : Antitone (loss V R) :=
  fun _ _ h => sum_le_sum fun _ _ => sum_le_sum fun _ _ => ex_anti h _

theorem loss_triangle (U V R : Field (Box n) SU2) (t : ℝ) :
    loss U R (2*t) ≤ loss U V t + loss V R t := by
  simp only [loss, ← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun i _ =>
    max_le ?_ (add_nonneg (ex_nn _ _) (ex_nn _ _))
  have h := add_le_add (le_max_left (gap (U (x,i)) (V (x,i))-t) 0)
    (le_max_left (gap (V (x,i)) (R (x,i))-t) 0)
  exact le_trans (by linarith only [triangle (U (x,i)) (V (x,i)) (R (x,i))]) h

theorem loss_copy (k : ℕ) (V R : Field (Box n) SU2) {t : ℝ} (ht : 0 ≤ t) :
    loss (copy k V) (copy k R) t = (2*(k:ℝ)+1)^3 * loss V R t := by
  rw [loss,loss,← cells k,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have he : ∀ z ∈ tile k, excess t
      (gap (copy k V (point k n x z,i)) (copy k R (point k n x z,i))) =
      if ∀ a ∈ ({i} : Finset Axis), z a = k then excess t (gap (V (x,i)) (R (x,i))) else 0 := by
    intro z hz
    rw [copy_point V x hz,copy_point R x hz]
    by_cases hi : z i = k <;> simp [replica,hi,gap,excess,ht]
  rw [sum_congr rfl he,← sum_filter,sum_const,nsmul_eq_mul,seam_count]
  simp

/-- Only the curvature at the finest end, and the actual kernel noise
at every step. -/
def charges : (n : Axis → ℕ) → [∀ i, NeZero (n i)] → (a : Schedule) →
    (r : Trees n a) → Field (Box n) SU2 → Trees.Inputs r → ℝ → ℝ
  | _, _, [], _, V, _, t => ∑ x, high V t x
  | n, _, (k,_) :: a, r, V, y, t =>
    let U := (forest k r.1).fix y.1
    charges (dilate k n) a r.2 U y.2 t + ∑ x, draw U V t x

/-- Distances from the next field, with no derivative of a
normalization or choice of a principal logarithm. -/
def adjacentLoss : (n : Axis → ℕ) → [∀ i, NeZero (n i)] → (a : Schedule) →
    (r : Trees n a) → Field (Box n) SU2 → Trees.Inputs r → ℝ → ℝ
  | _, _, [], _, _, _, _ => 0
  | n, _, (k,_) :: a, r, V, y, t =>
    let U := (forest k r.1).fix y.1
    adjacentLoss (dilate k n) a r.2 U y.2 t + loss U (copy k V) t

/-- Distances of all intermediate links from the repeated copy of a
single reference field on the terminal lattice. -/
def deviations : (n : Axis → ℕ) → [∀ i, NeZero (n i)] → (a : Schedule) →
    (r : Trees n a) → Field (Box n) SU2 → Trees.Inputs r → ℝ → ℝ
  | _, _, [], _, _, _, _ => 0
  | n, _, (k,_) :: a, r, R, y, t =>
    let U := (forest k r.1).fix y.1
    deviations (dilate k n) a r.2 (copy k R) y.2 t + loss U (copy k R) t

def propagation : Schedule → ℝ
  | [] => 1
  | (k,_) :: a => price k * propagation a

def seams : Schedule → ℝ
  | [] => 1
  | (k,_) :: a => 2 * seams a * (2*(k:ℝ)+1)^3

theorem propagation_ge (a : Schedule) : 1 ≤ propagation a := by
  induction a with
  | nil => exact le_rfl
  | cons u a ih =>
    obtain ⟨k,s⟩ := u
    exact one_le_mul_of_one_le_of_one_le (price_ge k) ih

theorem side_ge (k : ℕ) : 1 ≤ (2*(k:ℝ)+1)^3 :=
  one_le_pow₀ (le_add_of_nonneg_left (by positivity))

theorem seams_ge (a : Schedule) : 1 ≤ seams a := by
  induction a with
  | nil => exact le_rfl
  | cons u a ih =>
    obtain ⟨k,s⟩ := u
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) ih) (side_ge k)

variable {a : Schedule}

theorem adjacent_nonneg (r : Trees n a) (V : Field (Box n) SU2) (y : Trees.Inputs r) (t : ℝ) :
    0 ≤ adjacentLoss n a r V y t := by
  induction a generalizing n with
  | nil => exact le_rfl
  | cons u a ih =>
    obtain ⟨k,s⟩ := u
    exact add_nonneg (ih r.2 ((forest k r.1).fix y.1) y.2) (loss_nn _ _ _)

theorem adjacent_anti (r : Trees n a) (V : Field (Box n) SU2) (y : Trees.Inputs r) :
    Antitone (adjacentLoss n a r V y) := by
  induction a generalizing n with
  | nil => exact fun _ _ _ => le_rfl
  | cons u a ih =>
    obtain ⟨k,s⟩ := u
    exact fun _ _ h => add_le_add (ih r.2 ((forest k r.1).fix y.1) y.2 h) (loss_anti _ _ h)

/-- No intermediate plaquette is needed on the right, even when the
successive block sizes and kernel strengths differ. -/
theorem propagate (r : Trees n a) (V : Field (Box n) SU2) (y : Trees.Inputs r)
    {t : ℝ} (ht : 0 ≤ t) :
    adjacentLoss n a r V y (propagation a * t) + ∑ x, high V (propagation a * t) x ≤
      propagation a * charges n a r V y t := by
  induction a generalizing n with
  | nil => simp [adjacentLoss,propagation,charges]
  | cons u a ih =>
    obtain ⟨k,s⟩ := u
    let U := (forest k r.1).fix y.1
    let d := propagation a * t
    have htd : t ≤ d := le_mul_of_one_le_left ht (propagation_ge a)
    have hd := ht.trans htd
    have hp := price_ge k
    have hl := adjacent_anti r.2 U y.2 (le_mul_of_one_le_left hd hp)
    have hs := step (rooted_fix k r.1 y.1) V hd
    have hw : (∑ x, draw U V d x) ≤ propagation a * ∑ x, draw U V t x :=
      (sum_le_sum fun _ _ => sum_le_sum fun _ _ => ex_anti htd _).trans
        (le_mul_of_one_le_left (sum_nonneg fun x _ => draw_nn U V t x) (propagation_ge a))
    simp only [adjacentLoss,propagation,charges,mul_assoc]
    rw [add_assoc]
    refine le_trans (add_le_add (hl.trans
      (le_mul_of_one_le_left (adjacent_nonneg r.2 U y.2 d) hp)) hs) ?_
    rw [← mul_add,← add_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hp)
    rw [mul_add (propagation a)]
    exact add_le_add (ih r.2 U y.2) hw

/-- Comparison to a repeated copy. The third power of the side
counts the transverse positions on a seam. -/
theorem comparison (r : Trees n a) (V R : Field (Box n) SU2) (y : Trees.Inputs r)
    {t : ℝ} (ht : 0 ≤ t) :
    deviations n a r R y (2^a.length * t) ≤
      seams a * (adjacentLoss n a r V y t + loss V R t) := by
  induction a generalizing n t with
  | nil => simpa [deviations,seams,adjacentLoss] using loss_nn V R t
  | cons u a ih =>
    obtain ⟨k,s⟩ := u
    let U := (forest k r.1).fix y.1
    have h2 : t ≤ 2*t := le_mul_of_one_le_left ht (by norm_num)
    have h := ih r.2 U (copy k R) y.2 (ht.trans h2)
    have he := loss_triangle U (copy k V) (copy k R) t
    rw [loss_copy k V R ht] at he
    have hh := add_le_add (adjacent_anti r.2 U y.2 h2) he
    have hr := loss_anti U (copy k R) (le_mul_of_one_le_left (ht.trans h2)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := a.length)))
    have hm := seams_ge a
    have hn := zero_le_one.trans hm
    have ha := side_ge k
    have hx := loss_nn U (copy k V) t
    have hy := loss_nn V R t
    have hz := adjacent_nonneg r.2 U y.2 t
    simp only [deviations,adjacentLoss,seams,List.length_cons,pow_succ (2:ℝ) a.length,mul_assoc]
    refine (add_le_add (h.trans (mul_le_mul_of_nonneg_left hh hn)) (hr.trans he)).trans ?_
    generalize adjacentLoss (dilate k n) a r.2 U y.2 t = A,
      loss U (copy k V) t = B, loss V R t = D,
      (2*(k:ℝ)+1)^3 = p, seams a = q at *
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (mul_nonneg hn (add_nonneg hz hx)),
      mul_nonneg (sub_nonneg.mpr hm) (add_nonneg hx (mul_nonneg (zero_le_one.trans ha) hy)),
      mul_nonneg hn hz]

/-- The constants use only the schedule. The history is arbitrary, so
the bound also holds under any reweighting of the conditional law. -/
theorem history (r : Trees n a) (V : Field (Box n) SU2) (y : Trees.Inputs r)
    {t : ℝ} (ht : 0 ≤ t) :
    deviations n a r V y (2^a.length * (propagation a * t)) ≤
      seams a * (propagation a * charges n a r V y t) := by
  have hd := mul_nonneg (zero_le_one.trans (propagation_ge a)) ht
  have h := comparison r V V y hd
  have hz : loss V V (propagation a * t) = 0 := by simp [loss,excess,gap,hd]
  rw [hz,add_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (sum_nonneg fun x _ => high_nn V _ x)).trans
      (propagate r V y ht)) (zero_le_one.trans (seams_ge a)))

end Envelope
end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge
