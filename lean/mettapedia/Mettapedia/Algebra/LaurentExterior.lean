import Mettapedia.Algebra.LaurentAxis
import Mathlib.Tactic.Ring

/-!
# Exterior differences on Laurent tensors

Each argument has its own exterior degree. The boundary in one argument
is contraction with the tuple of Laurent differences for that argument.
Different arguments commute. Within a single argument the signs come
from the increasing order on the directions.
-/

noncomputable section
set_option autoImplicit false
open Finset

namespace Mettapedia.Algebra.Laurent

abbrev Form (J D P : Type*) := (J → Finset D) → Poly P

namespace Form

variable {J D P : Type*} [DecidableEq J]

/-- A homogeneous component in one argument, with all other arguments free. -/
def Degree (j : J) (k : ℕ) (u : Form J D P) : Prop :=
  ∀ c, (c j).card ≠ k → u c = 0

def change (j : J) (f : Finset D → Finset D) (c : J → Finset D) :=
  Function.update c j (f (c j))

@[simp] theorem change_at (j : J) (f : Finset D → Finset D) (c : J → Finset D) :
    change j f c j = f (c j) := by simp [change]

@[simp] theorem change_ne {j k : J} (h : j ≠ k) (f : Finset D → Finset D) (c : J → Finset D) :
    change j f c k = c k := by simp [change, h.symm]

theorem change_two (j : J) (f g : Finset D → Finset D) (c : J → Finset D) :
    change j f (change j g c) = change j (fun s => f (g s)) c := by
  simp [change]

theorem change_comm {j k : J} (h : j ≠ k) (f g : Finset D → Finset D) (c : J → Finset D) :
    change j f (change k g c) = change k g (change j f c) := by
  ext i : 1
  by_cases hj : j = i
  · subst i; simp [h.symm]
  by_cases hk : k = i
  · subst i; simp [h]
  simp [hj, hk]

variable [LinearOrder D]

/-- Sign of adjoining a direction to an oriented mask. -/
def orient (d : D) (s : Finset D) : ℝ := (-1)^((s.filter (· < d)).card)

theorem orient_insert (d e : D) (s : Finset D) (he : e ∉ s) :
    orient d (insert e s) = if e < d then -orient d s else orient d s := by
  simp only [orient, filter_insert]
  split
  · rw [card_insert_of_notMem (by simp [he]), pow_succ]
    ring
  · rfl

theorem orient_erase (d e : D) (s : Finset D) (he : e ∈ s) :
    orient d (s.erase e) = if e < d then -orient d s else orient d s := by
  have hh := orient_insert d e (s.erase e) (notMem_erase _ _)
  rw [insert_erase he] at hh
  split <;> split at hh <;> first | contradiction | exact hh.symm | simp [hh]

theorem orient_sq (d : D) (s : Finset D) : orient d s * orient d s = 1 := by
  unfold orient
  rw [← mul_pow]
  simp

/-- A summand of contraction with an operator-valued covector. -/
def lower (j : J) (d : D) (t : Module.End ℝ (Poly P)) : Module.End ℝ (Form J D P) where
  toFun u c := if d ∈ c j then 0 else orient d (c j) • t (u (change j (insert d) c))
  map_add' u v := by ext c : 1; simp only [Pi.add_apply, map_add, smul_add]; split <;> simp
  map_smul' a u := by
    ext c : 1
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul]
    split <;> simp [smul_comm (orient d (c j)) a]

/-- A summand of exterior multiplication. -/
def raise (j : J) (d : D) (t : Module.End ℝ (Poly P)) : Module.End ℝ (Form J D P) where
  toFun u c := if d ∈ c j then orient d (c j) • t (u (change j (fun s => s.erase d) c)) else 0
  map_add' u v := by ext c : 1; simp only [Pi.add_apply, map_add, smul_add]; split <;> simp
  map_smul' a u := by
    ext c : 1
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul]
    split <;> simp [smul_comm (orient d (c j)) a]

theorem lower_apply (j : J) (d : D) (t : Module.End ℝ (Poly P)) (u : Form J D P)
    (c : J → Finset D) :
    lower j d t u c = if d ∈ c j then 0 else orient d (c j) • t (u (change j (insert d) c)) :=
  rfl

theorem raise_apply (j : J) (d : D) (t : Module.End ℝ (Poly P)) (u : Form J D P)
    (c : J → Finset D) :
    raise j d t u c = if d ∈ c j then orient d (c j) • t (u (change j (fun s => s.erase d) c))
      else 0 := rfl

section Relations
variable {j k : J} {d e : D} {t u : Module.End ℝ (Poly P)}

theorem lower_comm (hj : j ≠ k) (ht : Commute t u) :
    Commute (lower j d t) (lower k e u) := by
  apply LinearMap.ext
  intro x
  funext c
  simp only [Module.End.mul_apply, lower_apply, change_ne hj, change_ne hj.symm,
    change_comm hj]
  split_ifs <;> simp [map_smul]
  rw [smul_comm, show ∀ p, t (u p) = u (t p) from fun p => LinearMap.congr_fun ht p]

theorem lower_raise_comm (hj : j ≠ k) (ht : Commute t u) :
    Commute (lower j d t) (raise k e u) := by
  apply LinearMap.ext
  intro x
  funext c
  simp only [Module.End.mul_apply, lower_apply, raise_apply, change_ne hj, change_ne hj.symm,
    change_comm hj]
  split_ifs <;> simp [map_smul]
  rw [smul_comm, show ∀ p, t (u p) = u (t p) from fun p => LinearMap.congr_fun ht p]

theorem lower_swap (j : J) (ht : Commute t u) :
    lower j d t * lower j e u = -(lower j e u * lower j d t) := by
  apply LinearMap.ext
  intro x
  funext c
  simp only [Module.End.mul_apply, LinearMap.neg_apply, Pi.neg_apply, lower_apply, change_at]
  by_cases he : e ∈ c j
  · simp [he]
  by_cases hd : d ∈ c j
  · simp [hd]
  by_cases h : d = e
  · subst d; simp
  simp only [hd, he, mem_insert, h, Ne.symm h, or_self, ite_false, map_smul,
    change_two, orient_insert _ d _ hd, orient_insert _ e _ he]
  rw [show ∀ p, t (u p) = u (t p) from fun p => LinearMap.congr_fun ht p]
  simp only [insert_comm e d]
  rcases lt_or_gt_of_ne h with h' | h'
  · simp [h', not_lt.mpr h'.le, smul_comm (orient d (c j)) (orient e (c j))]
  · simp [h', not_lt.mpr h'.le, smul_comm (orient d (c j)) (orient e (c j))]

theorem lower_raise_swap (j : J) (h : d ≠ e) (ht : Commute t u) :
    lower j d t * raise j e u = -(raise j e u * lower j d t) := by
  apply LinearMap.ext
  intro x
  funext c
  simp only [Module.End.mul_apply, LinearMap.neg_apply, Pi.neg_apply, lower_apply,
    raise_apply, change_at]
  by_cases he : e ∈ c j
  case neg => simp [he, h.symm]
  by_cases hd : d ∈ c j
  · simp [hd, h]
  simp only [hd, he, mem_insert, mem_erase, h.symm, or_true, and_false, ite_false,
    ite_true, map_smul, change_two, orient_insert _ d _ hd, orient_erase _ e _ he]
  rw [show ∀ p, t (u p) = u (t p) from fun p => LinearMap.congr_fun ht p]
  simp only [erase_insert_of_ne h]
  rcases lt_or_gt_of_ne h with h' | h'
  · simp [h', not_lt.mpr h'.le, smul_comm (orient d (c j)) (orient e (c j))]
  · simp [h', not_lt.mpr h'.le, smul_comm (orient d (c j)) (orient e (c j))]

end Relations

variable [AddCommGroup P]

/-- Projection in a coordinate direction. A component containing
the corresponding exterior direction projects to zero. -/
def project (j : J) (d : D) (a : Axis P) : Module.End ℝ (Form J D P) where
  toFun x c := if d ∈ c j then 0 else a.eval (x c)
  map_add' u v := by ext c : 1; simp only [Pi.add_apply, map_add]; split <;> simp
  map_smul' r u := by ext c : 1; simp only [Pi.smul_apply, RingHom.id_apply, map_smul]; split <;> simp

omit [DecidableEq J] in
theorem project_apply (j : J) (d : D) (a : Axis P) (x : Form J D P) (c : J → Finset D) :
    project j d a x c = if d ∈ c j then 0 else a.eval (x c) := rfl

theorem lower_raise (j : J) (d : D) (a : Axis P) :
    lower j d (diff a.step) * raise j d a.divide +
      raise j d a.divide * lower j d (diff a.step) = 1 - project j d a := by
  apply LinearMap.ext
  intro x
  funext c
  simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.sub_apply,
    Module.End.one_apply, Pi.add_apply, Pi.sub_apply, lower_apply, raise_apply,
    project_apply, change_at]
  by_cases h : d ∈ c j
  · have hh : change j (insert d) (change j (fun s => s.erase d) c) = c := by
      simp [change, h]
    simp [h, hh, orient_erase d d _ h, smul_smul, orient_sq,
      ← Module.End.mul_apply, a.divide_diff]
  · have hh : change j (fun s => s.erase d) (change j (insert d) c) = c := by
      simp [change, h]
    simp [h, hh, orient_insert d d _ h, smul_smul, orient_sq,
      ← Module.End.mul_apply, a.diff_divide]

/-- A tuple of exponent directions with compatible integer coordinates. -/
structure Frame (D P : Type*) [AddCommGroup P] where
  axis : D → Axis P
  orthogonal : ∀ i j, i ≠ j → (axis i).pos (axis j).step = 0

def Frame.steps (a : Frame D P) (d : D) : P := (a.axis d).step

variable [Fintype D]

/-- Contraction in one argument with the differences of a given stencil. -/
def boundary (j : J) (v : D → P) : Module.End ℝ (Form J D P) :=
  ∑ d, lower j d (diff (v d))

theorem boundary_comm {j k : J} (h : j ≠ k) (v w : D → P) :
    Commute (boundary j v) (boundary k w) :=
  Commute.sum_left _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ =>
    lower_comm h (diff_comm _ _)

@[simp] theorem boundary_sq (j : J) (v : D → P) : boundary j v * boundary j v = 0 := by
  let f := fun d => lower j d (diff (v d))
  have h (e : D) : (∑ d, f d) * f e = -(f e * (∑ d, f d)) := by
    rw [sum_mul, mul_sum]
    refine Eq.trans ?_ (sum_neg_distrib (s := univ) (fun d => f e * f d))
    exact sum_congr rfl fun d _ => lower_swap j (diff_comm _ _)
  change (∑ d, f d) * (∑ d, f d) = 0
  have he : (∑ d, f d) * (∑ d, f d) = -((∑ d, f d) * (∑ d, f d)) := by
    conv_lhs => rw [mul_sum]
    conv_rhs => rw [sum_mul]
    refine Eq.trans ?_ (sum_neg_distrib (s := univ) (fun e => f e * (∑ d, f d)))
    exact sum_congr rfl fun e _ => h e
  apply LinearMap.ext
  intro x
  funext c
  ext p
  exact eq_zero_of_neg_eq (congrArg (fun u : Module.End ℝ (Form J D P) => u x c p) he.symm)

@[simp] theorem boundary_twice (j : J) (v : D → P) (x : Form J D P) :
    boundary j v (boundary j v x) = 0 := LinearMap.congr_fun (boundary_sq j v) x

theorem boundary_raise (j : J) (a : Frame D P) (d : D) :
    boundary j a.steps * raise j d (a.axis d).divide +
    raise j d (a.axis d).divide * boundary j a.steps =
    1 - project j d (a.axis d) := by
  unfold boundary
  rw [sum_mul, mul_sum, ← sum_add_distrib, sum_eq_single d]
  · exact lower_raise j d _
  · intro e _ he
    unfold Frame.steps
    rw [lower_raise_swap j he ((a.axis d).divide_comm
      (a.orthogonal d e he.symm)).symm]
    exact neg_add_cancel (raise j d (a.axis d).divide * lower j e (diff (a.axis e).step))
  · simp

theorem boundary_project (j : J) (a : Frame D P) (d : D) :
    Commute (boundary j a.steps) (project j d (a.axis d)) := by
  have h := boundary_raise j a d
  replace h := congrArg (fun u : Module.End ℝ (Form J D P) => 1 - u) h
  have hh : 1 - (1 - project j d (a.axis d)) = project j d (a.axis d) :=
    sub_sub_cancel (1 : Module.End ℝ (Form J D P)) (project j d (a.axis d))
  replace h := h.trans hh
  show _ * _ = _ * _
  rw [← h]
  apply LinearMap.ext
  intro x
  simp [Module.End.mul_apply]

omit [Fintype D] [AddCommGroup P] in
theorem degree_raise {j : J} {k : ℕ} {x : Form J D P} (hx : Degree j k x)
    (d : D) (t : Module.End ℝ (Poly P)) : Degree j (k + 1) (raise j d t x) := by
  intro c hc
  rw [raise_apply]
  split
  next hd =>
    rw [hx, map_zero, smul_zero]
    rw [change_at, card_erase_of_mem hd]
    have := card_pos.mpr ⟨d,hd⟩
    omega
  · rfl

theorem degree_boundary {j : J} {k : ℕ} {x : Form J D P} (hx : Degree j k x)
    (v : D → P) : Degree j (k - 1) (boundary j v x) := by
  intro c hc
  rw [boundary, LinearMap.sum_apply, Finset.sum_apply]
  apply sum_eq_zero
  intro d _
  rw [lower_apply]
  split
  · rfl
  next hd =>
    rw [hx, map_zero, smul_zero]
    rw [change_at, card_insert_of_notMem hd]
    omega

theorem degree_boundary_other {i j : J} (h : i ≠ j) {k : ℕ} {x : Form J D P}
    (hx : Degree i k x) (v : D → P) : Degree i k (boundary j v x) := by
  intro c hc
  rw [boundary, LinearMap.sum_apply, Finset.sum_apply]
  apply sum_eq_zero
  intro d _
  rw [lower_apply]
  split
  · rfl
  · rw [hx, map_zero, smul_zero]
    rwa [change_ne h.symm]

/-- Project successively onto the chosen coordinate hyperplanes. -/
def projectList (j : J) (a : Frame D P) : List D → Module.End ℝ (Form J D P)
  | [] => 1
  | d :: l => projectList j a l * project j d (a.axis d)

/-- Fill successively with the difference quotients in these directions. -/
def fillList (j : J) (a : Frame D P) : List D → Module.End ℝ (Form J D P)
  | [] => 0
  | d :: l => raise j d (a.axis d).divide + fillList j a l * project j d (a.axis d)

/-- Chain homotopy from the identity to evaluation at one. -/
theorem fill_identity (j : J) (a : Frame D P) (l : List D) (x : Form J D P) :
    boundary j a.steps (fillList j a l x) + fillList j a l (boundary j a.steps x) =
    x - projectList j a l x := by
  induction l generalizing x with
  | nil => simp [fillList, projectList]
  | cons d l ih =>
    have h := LinearMap.congr_fun (boundary_raise j a d) x
    have hc : boundary j a.steps (project j d (a.axis d) x) =
        project j d (a.axis d) (boundary j a.steps x) := LinearMap.congr_fun (boundary_project j a d) x
    simp only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.one_apply,
      Module.End.mul_apply] at h
    simp only [fillList, projectList, LinearMap.add_apply, Module.End.mul_apply, map_add]
    rw [add_add_add_comm, h, ← hc, ih]
    abel

omit [DecidableEq J] [Fintype D] in
theorem degree_project (i j : J) {k : ℕ} {x : Form J D P} (hx : Degree i k x)
    (d : D) (a : Axis P) : Degree i k (project j d a x) := by
  intro c hc
  simp [project_apply, hx c hc]

omit [Fintype D] in
theorem degree_fill {j : J} {k : ℕ} {x : Form J D P} (hx : Degree j k x)
    (a : Frame D P) (l : List D) : Degree j (k + 1) (fillList j a l x) := by
  induction l generalizing x with
  | nil => intro c _; simp [fillList]
  | cons d l ih =>
    intro c hc
    simp only [fillList, LinearMap.add_apply, Module.End.mul_apply, Pi.add_apply]
    rw [degree_raise hx _ _ c hc, ih (degree_project _ _ hx _ _) c hc, add_zero]

omit [Fintype D] in
theorem degree_fill_other {i j : J} (h : i ≠ j) {k : ℕ} {x : Form J D P} (hx : Degree i k x)
    (a : Frame D P) (l : List D) : Degree i k (fillList j a l x) := by
  induction l generalizing x with
  | nil => intro c _; simp [fillList]
  | cons d l ih =>
    intro c hc
    simp only [fillList, LinearMap.add_apply, Module.End.mul_apply, Pi.add_apply]
    rw [ih (degree_project _ _ hx _ _) c hc, add_zero, raise_apply]
    split
    · rw [hx, map_zero, smul_zero]
      rwa [change_ne h.symm]
    · rfl

omit [DecidableEq J] [Fintype D] in
theorem projectList_zero (j : J) (a : Frame D P) (l : List D) (x : Form J D P)
    (c : J → Finset D) (h : x c = 0 ∨ ∃ d ∈ l, d ∈ c j) :
    projectList j a l x c = 0 := by
  induction l generalizing x with
  | nil => simpa [projectList] using h
  | cons d l ih =>
    rw [projectList, Module.End.mul_apply]
    apply ih
    rcases h with hx | ⟨e, he, hec⟩
    · left; simp [project_apply, hx]
    · rcases List.mem_cons.mp he with rfl | he
      · left; simp [project_apply, hec]
      · exact Or.inr ⟨e, he, hec⟩

def fill (j : J) (a : Frame D P) : Module.End ℝ (Form J D P) := fillList j a univ.toList

theorem boundary_fill {j : J} (a : Frame D P) {x : Form J D P}
    (hc : boundary j a.steps x = 0) (h : ∀ c, c j = ∅ → x c = 0) :
    boundary j a.steps (fill j a x) = x := by
  have he : projectList j a univ.toList x = 0 := by
    funext c
    apply projectList_zero
    by_cases hz : c j = ∅
    · exact Or.inl (h c hz)
    · obtain ⟨d,hd⟩ := Finset.nonempty_iff_ne_empty.mpr hz
      exact Or.inr ⟨d, by simp, hd⟩
  simpa only [hc, map_zero, add_zero, he, sub_zero, fill] using fill_identity j a univ.toList x

/-- A difference in another argument passes through a lift whenever the
coordinates used in that lift annihilate all its shifts. -/
theorem boundary_fill_comm {i j : J} (h : i ≠ j) (v : D → P) (a : Frame D P)
    (ho : ∀ d e, (a.axis d).pos (v e) = 0) :
    Commute (boundary i v) (fill j a) := by
  have hp (d : D) : Commute (boundary i v) (project j d (a.axis d)) := by
    refine Commute.sum_left _ _ _ fun e _ => ?_
    apply LinearMap.ext
    intro x
    funext c
    simp only [Module.End.mul_apply, lower_apply, project_apply, change_ne h]
    split_ifs <;> simp [map_smul]
    rw [show ∀ p, diff (v e) ((a.axis d).eval p) = (a.axis d).eval (diff (v e) p) from
      fun p => LinearMap.congr_fun ((a.axis d).eval_comm (ho d e)).symm p]
  unfold fill
  induction (univ : Finset D).toList with
  | nil => exact Commute.zero_right _
  | cons d l ih =>
    rw [fillList]
    refine Commute.add_right ?_ (ih.mul_right (hp d))
    exact Commute.sum_left _ _ _ fun e _ =>
      lower_raise_comm h ((a.axis d).divide_comm (ho d e)).symm

/-- Apply an exponent map to each coefficient. -/
def push (r : P → P) : Module.End ℝ (Form J D P) where
  toFun x c := extend (mono ∘ r) (x c)
  map_add' u v := by ext c : 1; simp
  map_smul' t u := by ext c : 1; simp

omit [DecidableEq J] [LinearOrder D] [Fintype D] [AddCommGroup P] in
theorem push_apply (r : P → P) (x : Form J D P) (c : J → Finset D) :
    push r x c = extend (mono ∘ r) (x c) := rfl

theorem push_boundary (j : J) {r : P → P} {v w : D → P}
    (h : ∀ d x, r (x + v d) = r x + w d) :
    push r * boundary j v = boundary j w * push r := by
  have he (d : D) : extend (mono ∘ r) * diff (v d) = diff (w d) * extend (mono ∘ r) := by
    apply ext_mono
    intro x
    simp [Module.End.mul_apply, h]
  unfold boundary
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun d _ => ?_
  apply LinearMap.ext
  intro x
  funext c
  simp only [Module.End.mul_apply, push_apply, lower_apply]
  split
  · exact map_zero _
  · rw [map_smul, show ∀ p, extend (mono ∘ r) (diff (v d) p) =
      diff (w d) (extend (mono ∘ r) p) from fun p => LinearMap.congr_fun (he d) p]

/-- Successively set the selected exponent coordinates to zero. -/
def Frame.resetList (a : Frame D P) : List D → P → P
  | [] => id
  | d :: l => a.resetList l ∘ (a.axis d).origin

def Frame.reset (a : Frame D P) : P → P := a.resetList univ.toList

omit [DecidableEq J] [Fintype D] in
theorem projectList_scalar (j : J) (a : Frame D P) (l : List D) (x : Form J D P)
    (c : J → Finset D) (h : c j = ∅) :
    projectList j a l x c = push (a.resetList l) x c := by
  induction l generalizing x with
  | nil =>
    have he : extend (mono (P := P) ∘ id) = 1 := by apply ext_mono; intro y; simp
    rw [projectList, Module.End.one_apply, push_apply, Frame.resetList, he, Module.End.one_apply]
  | cons d l ih =>
    rw [projectList, Module.End.mul_apply, ih, push_apply, project_apply, h,
      ite_eq_right (notMem_empty _), push_apply, Frame.resetList]
    have he : extend (mono ∘ a.resetList l) * (a.axis d).eval =
        extend (mono ∘ a.resetList l ∘ (a.axis d).origin) := by
      apply ext_mono
      intro y
      simp [Module.End.mul_apply]
    exact LinearMap.congr_fun he _

theorem boundary_fill_scalar {j : J} (a : Frame D P) {x : Form J D P}
    (hx : Degree j 0 x) :
    boundary j a.steps (fill j a x) = x - push a.reset x := by
  have hc : boundary j a.steps x = 0 := by
    funext c
    rw [boundary, LinearMap.sum_apply, Finset.sum_apply]
    apply sum_eq_zero
    intro d _
    rw [lower_apply]
    split
    · rfl
    next hd =>
      rw [hx, map_zero, smul_zero]
      rw [change_at, card_insert_of_notMem hd]
      omega
  have he : projectList j a univ.toList x = push a.reset x := by
    funext c
    by_cases hz : c j = ∅
    · exact projectList_scalar j a _ x c hz
    · have h₀ := hx c (by simpa using hz)
      rw [projectList_zero _ _ _ _ _ (Or.inl h₀), push_apply, h₀, map_zero]
  simpa only [hc, map_zero, add_zero, he, fill] using fill_identity j a univ.toList x

/-- Vanishing of the constant Taylor coefficient at the Laurent identity. -/
def Vanishes (x : Form J D P) := ∀ c, aug (x c) = 0

/-- Vanishing of the linear Taylor coefficients at the Laurent identity. -/
def FirstZero (x : Form J D P) := ∀ c (p : P →+ ℤ), moment p (x c) = 0

theorem vanishes_boundary (j : J) (v : D → P) (x : Form J D P) :
    Vanishes (boundary j v x) := by
  intro c
  rw [boundary, LinearMap.sum_apply, Finset.sum_apply, map_sum]
  apply sum_eq_zero
  intro d _
  rw [lower_apply]
  split <;> simp

theorem firstZero_boundary (j : J) (v : D → P) {x : Form J D P} (hx : Vanishes x) :
    FirstZero (boundary j v x) := by
  intro c p
  rw [boundary, LinearMap.sum_apply, Finset.sum_apply, map_sum]
  apply sum_eq_zero
  intro d _
  rw [lower_apply]
  split <;> simp [moment_diff, hx _]

theorem vanishes_fill (j : J) (a : Frame D P) {x : Form J D P} (hx : FirstZero x) :
    Vanishes (fill j a x) := by
  unfold fill
  induction (univ : Finset D).toList generalizing x with
  | nil => intro c; simp [fillList]
  | cons d l ih =>
    have he : FirstZero (project j d (a.axis d) x) := by
      intro c p
      rw [project_apply]
      split <;> simp [Axis.moment_eval, hx _ _]
    intro c
    simp only [fillList, LinearMap.add_apply, Pi.add_apply, Module.End.mul_apply,
      map_add, ih he c, add_zero, raise_apply]
    split <;> simp [hx _ _]

theorem boundary_fill_zero {j : J} (a : Frame D P) {x : Form J D P}
    (hx : Degree j 0 x) (h : Vanishes x) (hr : ∀ p, a.reset p = 0) :
    boundary j a.steps (fill j a x) = x := by
  have he : extend (mono ∘ a.reset) = (Finsupp.lsingle (R := ℝ) (M := ℝ) (0 : P)).comp aug := by
    apply ext_mono
    intro p
    rw [extend_mono, Function.comp_apply, hr, LinearMap.comp_apply, aug_mono]
    rfl
  rw [boundary_fill_scalar a hx]
  have hp : push a.reset x = 0 := by
    funext c
    rw [push_apply, he, LinearMap.comp_apply, h, map_zero]
    rfl
  rw [hp, sub_zero]

omit [Fintype D] [DecidableEq J] [LinearOrder D] [AddCommGroup P] in
theorem Degree.sub {j : J} {k : ℕ} {x y : Form J D P} (hx : Degree j k x) (hy : Degree j k y) :
    Degree j k (x - y) := by
  intro c hc
  rw [Pi.sub_apply, hx _ hc, hy _ hc, sub_zero]

omit [Fintype D] [DecidableEq J] [LinearOrder D] [AddCommGroup P] in
theorem Degree.push {j : J} {k : ℕ} {x : Form J D P} (hx : Degree j k x)
    (r : P → P) : Degree j k (Form.push r x) := by
  intro c hc
  rw [push_apply, hx _ hc, map_zero]

omit [DecidableEq J] [LinearOrder D] [AddCommGroup P] in
theorem Degree.top {j : J} {k : ℕ} {x : Form J D P} (hx : Degree j k x)
    (hk : Fintype.card D < k) : x = 0 := by
  funext c
  exact hx _ (ne_of_lt ((card_le_univ _).trans_lt hk))

theorem Degree.solve {j : J} {k : ℕ} {x : Form J D P} (hx : Degree j k x)
    (a : Frame D P) (hk : 0 < k) (hc : boundary j a.steps x = 0) :
    boundary j a.steps (fill j a x) = x :=
  boundary_fill a hc fun c he => hx c (by rw [he, card_empty]; exact hk.ne)

end Form
end Mettapedia.Algebra.Laurent
