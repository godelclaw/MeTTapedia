import Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock
import Mettapedia.QuantumTheory.YangMills.WilsonBianchi

/-!
# Centered integration from the Wilson action on rectangular tori

Carry the signed coordinate symmetries of the original Wilson density
through the normalized integration. Anchor gauges can be extended
arbitrarily off the retained sites. Each rectangle uses its own four
periods, including its time period.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock

open CenteredConnectors CenteredWords
open WilsonPathDispersion (Letter back)
open V14HypercubicFDCensus (Hypercubic4)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonBlockIntegration (potential)
open StrongCouplingCrossing (Plane)
open WilsonBianchi (potential_inverse potential_conjugate)

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

/-- Holonomy starting from a specified corner in two signed directions. -/
def face (e : Axis → X) (U : Field X SU2) (x : X) (a b : Letter) : SU2 :=
  CenteredWords.read e U x a * CenteredWords.read e U (x + delta e a) b *
    (CenteredWords.read e U (x + delta e b) a)⁻¹ * (CenteredWords.read e U x b)⁻¹

theorem face_gauge (e : Axis → X) (U : Field X SU2) (x : X) (a b : Letter) (g : X → SU2) :
    face e (gauge e g U) x a b = g x * face e U x a b * (g x)⁻¹ := by
  simp only [face, read_gauge, add_right_comm x (delta e a) (delta e b)]
  group

theorem face_swap (e : Axis → X) (U : Field X SU2) (x : X) (a b : Letter) :
    face e U x b a = (face e U x a b)⁻¹ := by
  unfold face
  group

theorem face_back (e : Axis → X) (U : Field X SU2) (x : X) (a b : Letter) :
    potential (face e U (x + delta e a) (back a) b) = potential (face e U x a b) := by
  have hh (y : X) : CenteredWords.read e U (y + delta e a) (back a) =
      (CenteredWords.read e U y a)⁻¹ := by
    rcases a with ⟨i,_|_⟩ <;> simp [CenteredWords.read, delta, back, ← sub_eq_add_neg]
  have hb : delta e (back a) = -delta e a := by
    rcases a with ⟨i,_|_⟩ <;> simp [delta, back]
  let g := (CenteredWords.read e U x a)⁻¹
  have he : face e U (x + delta e a) (back a) b =
      g * (face e U x a b)⁻¹ * g⁻¹ := by
    unfold face g
    rw [hb, add_neg_cancel_right, hh, add_right_comm x (delta e a) (delta e b), hh]
    group
  rw [he, potential_conjugate, potential_inverse]

variable [Fintype X]

def planeCost (e : Axis → X) (U : Field X SU2) (a b : Letter) : ℝ :=
  ∑ x, potential (face e U x a b)

theorem plane_swap (e : Axis → X) (U : Field X SU2) (a b : Letter) :
    planeCost e U b a = planeCost e U a b := by
  refine sum_congr rfl fun x _ => ?_
  rw [face_swap e U x a b, potential_inverse]

theorem plane_back (e : Axis → X) (U : Field X SU2) (a b : Letter) :
    planeCost e U (back a) b = planeCost e U a b := by
  symm
  exact Fintype.sum_equiv (Equiv.addRight (delta e a)) _ _
    (fun x => (face_back e U x a b).symm)

theorem plane_positive (e : Axis → X) (U : Field X SU2) (a b : Letter) :
    planeCost e U a b = planeCost e U (a.1,false) (b.1,false) := by
  have h (c d : Letter) : planeCost e U c d = planeCost e U (c.1,false) d := by
    rcases c with ⟨i,_|_⟩
    · rfl
    · exact plane_back e U (i,false) d
  rw [h a b, plane_swap e U b (a.1,false), h b, plane_swap]

theorem plane_zero (e : Axis → X) (U : Field X SU2) (a : Letter) :
    planeCost e U a a = 0 := by
  have hz : potential (1:SU2) = 0 := by
    have hv := SU2WilsonBlockIntegration.traceScore_eq_potential_sub_one (1 : SU2)
    rw [SU2WilsonBlockIntegration.traceScore_one] at hv
    linarith
  refine sum_eq_zero fun x _ => ?_
  rw [show face e U x a a = 1 by unfold face; group]
  exact hz

/-- Each unoriented plaquette occurs once. -/
def action (e : Axis → X) (U : Field X SU2) : ℝ :=
  ∑ p : Plane 4, planeCost e U (p.1.1,false) (p.1.2,false)

theorem cube_action (n : ℕ) (U : StrongCouplingCrossing.Link 4 n → SU2) :
    action (StrongCouplingCrossing.step (n := n)) U =
      SU2WilsonAssembly.ScaleTwo.totalAction n U := by
  rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply, Fintype.sum_prod_type, sum_comm]
  rfl

/-- The factor two between geometric planes and ordered pairs. The
identity applies to individual sites as well as a whole torus. -/
theorem ordered_planes (f : Axis → Axis → ℝ)
    (hs : ∀ i j, f j i = f i j) (hz : ∀ i, f i i = 0) :
    2 * ∑ p : Plane 4, f p.1.1 p.1.2 = ∑ i, ∑ j, f i j := by
  let G (i j : Axis) := if i < j then f i j else 0
  have ht : (∑ p : Plane 4, f p.1.1 p.1.2) = ∑ i, ∑ j, G i j := by
    have hh := Finset.sum_subtype (F := inferInstanceAs (Fintype (Plane 4)))
      (p := fun p : Axis × Axis => p.1 < p.2)
      (univ.filter fun p : Axis × Axis => p.1 < p.2) (by simp) (fun p => f p.1 p.2)
    rw [← hh, sum_filter, Fintype.sum_prod_type]
  rw [ht, two_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hij|rfl|hji
  · simp [G, hij, hij.not_gt]
  · simp [G, hz]
  · simp [G, hji, hji.not_gt, hs i j]

theorem two_action (e : Axis → X) (U : Field X SU2) :
    2 * action e U = ∑ i : Axis, ∑ j : Axis, planeCost e U (i,false) (j,false) :=
  ordered_planes (fun i j => planeCost e U (i,false) (j,false))
    (fun _ _ => plane_swap _ _ _ _) (fun _ => plane_zero _ _ _)

theorem action_gauge (e : Axis → X) (U : Field X SU2) (g : X → SU2) :
    action e (gauge e g U) = action e U := by
  simp only [action, planeCost, face_gauge, potential_conjugate]

variable [Fintype Y]

theorem action_pull {h : Hypercubic4} {e : Axis → X} {f : Axis → Y}
    {T : X ≃ Y} (ht : Respects h e f T) (U : Field Y SU2) :
    action e (pull h f T U) = action f U := by
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  rw [two_action, two_action]
  refine Fintype.sum_equiv h.perm _ _ fun i => Fintype.sum_equiv h.perm _ _ fun j => ?_
  refine Eq.trans ?_ (plane_positive f U (letter h (i,false)) (letter h (j,false)))
  refine Fintype.sum_equiv T _ _ fun x => ?_
  simp only [face, ht.read_map, ht _ _]

omit [Fintype X] in
@[fun_prop] private lemma continuous_read (e : Axis → X) (x : X) (a : Letter) :
    Continuous (fun U : Field X SU2 => CenteredWords.read e U x a) := by
  rcases a with ⟨i,_|_⟩ <;> simp [CenteredWords.read] <;> fun_prop

/-- Original density with normalized Haar reference. -/
def wilson (e : Axis → X) (β : ℝ) : C(Field X SU2, ℝ) :=
  ⟨fun U => Real.exp (-β * action e U), by unfold action planeCost face; fun_prop⟩


/-- The head of the schedule is the final integration. The pair gives
the cell radius (side length twice the radius plus one) and concentration. -/
abbrev Schedule := List (ℕ × ℝ)

def periods : (Axis → ℕ) → Schedule → Axis → ℕ
  | n, [] => n
  | n, (k, _) :: r => periods (dilate k n) r

instance periods_ne (n : Axis → ℕ) [∀ i, NeZero (n i)] (r : Schedule) (i : Axis) :
    NeZero (periods n r i) := by
  induction r generalizing n with
  | nil => exact (inferInstance : NeZero (n i))
  | cons a r ih =>
    rcases a with ⟨k,s⟩
    exact ih (dilate k n)

def evolve (β : ℝ) :
    (n : Axis → ℕ) → [∀ i, NeZero (n i)] → Schedule → C(Field (Box n) SU2, ℝ)
  | n, _, [] => wilson (unit n) β
  | n, _, (k, s) :: r => (rectangle k n).output s (evolve β (dilate k n) r)

variable (β : ℝ) (n : Axis → ℕ) [∀ i, NeZero (n i)]

theorem evolve_pos (r : Schedule) : ∀ U, 0 < evolve β n r U := by
  induction r generalizing n with
  | nil => exact fun _ => Real.exp_pos _
  | cons a r ih =>
    rcases a with ⟨k,s⟩
    exact (rectangle k n).output_pos s _ (ih _)

theorem evolve_partition (r : Schedule) :
    (∫ V, evolve β n r V) = ∫ U, wilson (unit (periods n r)) β U := by
  induction r generalizing n with
  | nil => rfl
  | cons a r ih =>
    rcases a with ⟨k,s⟩
    exact ((rectangle k n).partition s (evolve β (dilate k n) r)).trans (ih _)

theorem evolve_gauge (r : Schedule) (g : Box n → SU2) (V : Field (Box n) SU2) :
    evolve β n r (gauge (unit n) g V) = evolve β n r V := by
  induction r generalizing n with
  | nil => exact congrArg (fun t => Real.exp (-β * t)) (action_gauge (unit n) V g)
  | cons a r ih =>
    rcases a with ⟨k,s⟩
    let f := Function.extend (anchor k n) g (fun _ => 1)
    have he : f ∘ (rectangle k n).anchor = g :=
      funext fun x => (anchor_inj k n).extend_apply g (fun _ => 1) x
    have hh := (rectangle k n).output_gauge s _ f (ih _ f) V
    rw [he] at hh
    exact hh


open SU2WilsonCoordinates

/-- A pointwise estimate, uniform in all preceding concentrations, block
sides and periods. It also holds with the partition function divided out. -/
theorem evolve_log (k : ℕ) (s : ℝ) (r : Schedule) (V V' : Field (Box n) SU2) :
    |Real.log (evolve β n ((k,s)::r) V) - Real.log (evolve β n ((k,s)::r) V')| ≤
      |s| * ∑ l, ‖quaternion (V l) - quaternion (V' l)‖ :=
  (rectangle k n).log_output s _ (evolve_pos β (dilate k n) r) V V'

section
variable {n m : Axis → ℕ} (h : Hypercubic4) (he : ∀ i, n i = m (h.perm i))

def orient {u v : ℕ} (hv : u = v) (rev : Bool) : ZMod u ≃ ZMod v :=
  (if rev then Equiv.neg _ else Equiv.refl _).trans (Equiv.cast (congrArg ZMod hv))

/-- Rotate, reflect and translate the whole box, allowing its four periods
to be different. The translation is in units of the target lattice. -/
def motion (z : Box m) : Box n ≃ Box m :=
  (Equiv.piCongr h.perm (fun i => orient (he i) (h.reflected i))).trans (Equiv.addRight z)

theorem motion_apply (z : Box m) (x : Box n) (i : Axis) :
    motion h he z x (h.perm i) =
      orient (he i) (h.reflected i) (x i) + z (h.perm i) := by
  simp [motion, Equiv.piCongr_apply_apply]

private lemma shift {u v : ℕ} (hv : u = v) (r b : Bool) (x : ZMod u) (y : ZMod v)
    (p : Prop) [Decidable p] :
    orient hv r (x + (if b then - (if p then 1 else 0) else if p then 1 else 0)) + y =
      orient hv r x + y + (if b ^^ r then - (if p then 1 else 0) else if p then 1 else 0) := by
  subst v
  cases b <;> cases r <;> by_cases hp : p <;> simp [orient, hp] <;> abel

theorem motion_respects (z : Box m) : Respects h (unit n) (unit m) (motion h he z) := by
  rintro x ⟨i,b⟩
  funext j
  obtain ⟨l,rfl⟩ := h.perm.surjective j
  rw [motion_apply, Pi.add_apply, Pi.add_apply, motion_apply]
  by_cases hi : l = i
  · subst l
    cases hb : b <;> cases hr : h.reflected i <;> simpa [delta, unit, letter, hr, hb] using
      shift (he i) (h.reflected i) b (x i) (z (h.perm i)) (i = i)
  · cases b <;> cases hr : h.reflected i <;> simp [delta, unit, letter, hr,hi]

include he in
theorem fine_periods (k : ℕ) (i : Axis) : dilate k n i = dilate k m (h.perm i) :=
  congrArg ((2*k+1) * ·) (he i)

private lemma orient_scale {u v : ℕ} (hv : u = v) (r : Bool)
    (x : ZMod u) (b : ℕ) :
    orient (congrArg (b * ·) hv) r (scale b u x) = scale b v (orient hv r x) := by
  subst v
  cases r <;> simp [orient]

theorem motion_anchor (z : Box m) (k : ℕ) (x : Box n) :
    motion h (fine_periods h he k) (anchor k m z) (anchor k n x) =
      anchor k m (motion h he z x) := by
  funext j
  obtain ⟨i,rfl⟩ := h.perm.surjective j
  rw [motion_apply]
  simp only [anchor, motion_apply, map_add]
  rw [orient_scale (he i)]
end

theorem evolve_motion (r : Schedule) (h : Hypercubic4)
    (m : Axis → ℕ) [∀ i, NeZero (m i)] (he : ∀ i, n i = m (h.perm i))
    (z : Box m) (U : Field (Box m) SU2) :
    evolve β n r (pull h (unit m) (motion h he z) U) = evolve β m r U := by
  induction r generalizing n m with
  | nil => exact congrArg (fun t => Real.exp (-β * t)) (action_pull (motion_respects h he z) U)
  | cons a r ih =>
    rcases a with ⟨k,s⟩
    exact (rectangle k n).output_pull (rectangle k m) rfl s h
      (motion h he z) _ (motion_respects h (fine_periods h he k) (anchor k m z))
      (motion_anchor h he z k) _ _ (ih _ _ (fine_periods h he k) (anchor k m z)) U

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock
