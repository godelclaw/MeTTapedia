import Mettapedia.QuantumTheory.YangMills.CenteredDefect
import Mettapedia.QuantumTheory.YangMills.CenteredReachability

/-!
# An inherited region in the actual Wilson evolution

A fixed-radius cube follows its center in lattice units at each
level. A positive entry density can be small on every exterior
slice without being pointwise small. The same relative estimate
propagates through the full normalized kernels. A second estimate
for events outside the reachable set pays only for the links of the
moving cubes, even after conditioning on the terminal exterior.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior

open CenteredConnectors
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open Mettapedia.Combinatorics.PolymerGas.CoverBox (box)
open SU2WilsonAveragedKernel (rho_pos)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k R : ℕ}

def region (R : ℕ) (z : Box n) := (box R z : Set (Box n))

def internal (R : ℕ) (z : Box n) := (kept (region R z))ᶜ

@[simp] theorem mem_internal {z : Box n} {l : Box n × Axis} :
    l ∈ internal R z ↔ touches (region R z) l := by simp [internal]

def size (R : ℕ) := 8 * (2*R+1)^4

theorem internal_size (R : ℕ) (z : Box n) : #(internal R z) ≤ size R := by
  let L := box R z ×ˢ (univ : Finset Axis)
  let f (l : Box n × Axis) : Box n × Axis := (l.1 - unit n l.2,l.2)
  have he : internal R z ⊆ L ∪ L.image f := by
    rintro ⟨x,i⟩ h
    rcases mem_internal.mp h with h | h
    · exact mem_union_left _ (mem_product.mpr ⟨h,mem_univ _⟩)
    · exact mem_union_right _ (mem_image.mpr
        ⟨(x + unit n i,i),mem_product.mpr ⟨h,mem_univ _⟩, by simp [f]⟩)
  apply (card_le_card he).trans
  refine (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans ?_)
  have hc := Mettapedia.Combinatorics.PolymerGas.CoverBox.card R z
  simp only [L, card_product, card_univ, Axis, Fintype.card_fin, size]
  omega

theorem region_map (k R : ℕ) (z : Box (dilate k n)) :
    Set.MapsTo (parent k n) (region R z) (region R (parent k n z)) :=
  fun _ => parent_box z R

def loss (R : ℕ) (s t : ℝ) := (size R : ℝ) * toll s t

def retained (R : ℕ) (t : ℝ) (r : Schedule) :=
  (r.map (fun h => max 0 (1 - loss R h.2 t))).prod

theorem retained_range (R : ℕ) (t : ℝ) (r : Schedule) : retained R t r ∈ Set.Icc (0:ℝ) 1 := by
  induction r with
  | nil => simp [retained]
  | cons h r ih =>
    have hn : 0 ≤ loss R h.2 t := by unfold loss toll; positivity
    change max 0 (1 - loss R h.2 t) * retained R t r ∈ Set.Icc (0:ℝ) 1
    exact ⟨mul_nonneg (le_max_left _ _) ih.1, mul_le_one₀
      (max_le zero_le_one (sub_le_self _ hn)) ih.1 ih.2⟩

theorem loss_total (R : ℕ) (t : ℝ) {r : Schedule} {u : ℝ} (hu : ∀ h ∈ r, u ≤ h.2) :
    1 - retained R t r ≤ r.length * loss R u t := by
  induction r with
  | nil => simp [retained]
  | cons h r ih =>
    have hh := hu h (List.mem_cons_self ..)
    have he := ih (fun i hi => hu i (List.mem_cons_of_mem _ hi))
    have hm : loss R h.2 t ≤ loss R u t := by
      unfold loss toll
      gcongr
    have hc := retained_range R t r
    have hd := mul_le_mul_of_nonneg_right
      ((sub_le_sub_left hm 1).trans (le_max_right 0 _)) hc.1
    have hn : 0 ≤ loss R u t := by unfold loss toll; positivity
    change 1 - max 0 (1-loss R h.2 t) * retained R t r ≤ (r.length+1 : ℕ) * loss R u t
    push_cast
    linarith only [hd,he,mul_le_of_le_one_right hn hc.2]

variable {O : Set (Box (dilate k n))} {P : Set (Box n)}
    {A : C(Pair k n, ℝ)} {W Y : C(Config (dilate k n), ℝ)} {a s t β : ℝ}

theorem propagate (hp : Set.MapsTo (parent k n) O P)
    (ha : ∀ p, A p ∈ Set.Icc (0:ℝ) 1)
    (hw : ∀ U, 0 ≤ W U) (hc : ∀ U, mass O W U ≤ a * mass O Y U) (v : Config n) :
    mass P (update (fun _ => s) A W) v ≤ a * mass P ((rectangle k n).output s Y) v := by
  have he (V) : update (fun _ => s) A W V ≤ update (fun _ => s) (1 : C(Pair k n, ℝ)) W V := by
    rw [update_apply,update_apply]
    apply integral_mono (integrable_continuous_fun _ (by fun_prop))
      (integrable_continuous_fun _ (by fun_prop))
    intro U
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha _).2 (hw _))
      (prod_nonneg fun _ _ => (rho_pos _ _ _).le)
  refine le_trans (mass_mono _ he v) ?_
  have hi : ∀ U, mass O W U ≤ mass O (a • Y) U :=
    fun U => by rw [mass_smul]; exact hc U
  have hh := compare hp (s := fun _ => s) (t := fun _ => s) (A := 1)
    (fun _ _ => rfl) hi (fun _ _ _ _ _ _ => rfl) (fun _ => zero_le_one) v
  rwa [update_smul, mass_smul, update_one s Y] at hh

/-- The window begins after an arbitrary previous Wilson schedule r₀.
The two changing fields are the generated density with the entry
and exterior marks, and the set of outputs reachable through those
marks with small internal discrepancies. -/
inductive Window (β : ℝ) (r₀ : Schedule) (a t : ℝ) (R : ℕ) :
    (n : Axis → ℕ) → [∀ i, NeZero (n i)] → Schedule → Box n →
    C(Config n, ℝ) → Set (Config n) → Prop where
  | entry {n : Axis → ℕ} [∀ i, NeZero (n i)] (z : Box n) (W : C(Config n, ℝ))
      (hw : ∀ U, 0 ≤ W U)
      (he : ∀ U, mass (region R z) W U ≤ a * mass (region R z) (evolve β n r₀) U) :
      Window β r₀ a t R n [] z W {U | 0 < W U}
  | step {n : Axis → ℕ} [∀ i, NeZero (n i)] {r : Schedule} {k : ℕ} {s : ℝ}
      {z : Box (dilate k n)} {W : C(Config (dilate k n), ℝ)} {S : Set (Config (dilate k n))}
      (h : Window β r₀ a t R (dilate k n) r z W S)
      (A : C(Pair k n, ℝ)) (hs : 0 ≤ s)
      (ha : ∀ p, A p ∈ Set.Icc (0:ℝ) 1)
      (he : Local (region R z) (region R (parent k n z)) A) :
      Window β r₀ a t R n ((k,s)::r) (parent k n z) (update (fun _ => s) A W)
        {V | ∃ U ∈ S, 0 < A (V,U) ∧ safe k (internal R (parent k n z)) t V U}

variable {r₀ r : Schedule} {z : Box n} {F : C(Config n, ℝ)} {S : Set (Config n)}

theorem Window.bounds (h : Window β r₀ a t R n r z F S) :
    (∀ v, 0 ≤ F v) ∧
    (∀ v, mass (region R z) F v ≤ a * mass (region R z) (evolve β n (r ++ r₀)) v) ∧
    Reaches (region R z) F S (retained R t r) := by
  induction h with
  | entry z W hw he => exact ⟨hw,he,start hw _ (fun _ hu => hu)⟩
  | @step n hn r k s z W S _ A hs ha he ih =>
    let z' := parent k n z
    have hu := region_map (n := n) k R z
    have hn' := fun p => (ha p).1
    have hw := update_nn (fun _ => s) hn' ih.1
    refine ⟨hw,?_,?_⟩
    · intro v
      rw [List.cons_append,evolve]
      exact propagate hu ha ih.1 ih.2.1 _
    · have hq := ih.2.2.next hu he hn' hs (D := internal R z')
        (S' := {V | ∃ U ∈ S, 0 < A (V,U) ∧ safe k (internal R z') t V U})
        (fun _ hl => mem_internal.mp hl) (t := t) (fun U hU _ hV hf => ⟨U,hU,hV,hf⟩)
      obtain ⟨G,hg,hc,hm⟩ := hq
      refine ⟨G,hg,hc,fun v => le_trans ?_ (hm v)⟩
      have hh : 0 ≤ mass (region R z') (update (fun _ => s) A W) v := by
        rw [mass_apply]
        exact integral_nonneg fun _ => hw _
      apply mul_le_mul_of_nonneg_right _ hh
      apply mul_le_mul_of_nonneg_right _ (retained_range R t r).1
      unfold fraction
      refine max_le_max le_rfl (sub_le_sub_left ?_ 1)
      unfold loss
      rw [mul_comm (toll s t)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast internal_size R z')
        (Real.exp_pos _).le

/-- At every prescribed output exterior, bound the part of the full
Wilson density containing the given window and missing all its quiet
histories. The denominator includes the entire Wilson evolution. -/
theorem Window.conditional (h : Window β r₀ a t R n r z F S)
    {Y : Set (Config n)} (hY : MeasurableSet Y) (hm : Disjoint S Y) (v : Config n) :
    event (region R z) F Y v / mass (region R z) (evolve β n (r ++ r₀)) v ≤
      (1-retained R t r) * a := by
  have he := h.bounds
  apply (div_le_iff₀ (mass_pos (evolve_pos β n (r ++ r₀)) _ _)).mpr
  rw [mul_assoc]
  exact (he.2.2.miss hY hm v).trans (mul_le_mul_of_nonneg_left (he.2.1 v)
    (sub_nonneg.mpr (retained_range R t r).2))

theorem Window.total (h : Window β r₀ a t R n r z F S) (Y : Set (Config n)) (v : Config n) :
    event (region R z) F Y v / mass (region R z) (evolve β n (r ++ r₀)) v ≤ a := by
  have he := h.bounds
  exact (div_le_iff₀ (mass_pos (evolve_pos β n (r ++ r₀)) _ _)).mpr
    ((event_le he.1 _ _ _).trans (he.2.1 v))

theorem Window.miss (h : Window β r₀ a t R n r z F S) (ha : 0 ≤ a)
    {Y : Set (Config n)} (hY : MeasurableSet Y) (hm : Disjoint S Y) (v : Config n)
    {u : ℝ} (hu : ∀ i ∈ r, u ≤ i.2) :
    event (region R z) F Y v / mass (region R z) (evolve β n (r ++ r₀)) v ≤
      r.length * loss R u t * a :=
  (h.conditional hY hm v).trans (mul_le_mul_of_nonneg_right (loss_total R t hu) ha)

open CenteredDefect (Evolution Margin allowance)

/-- A family of marked Wilson windows, one per possible initial
location. The final exterior may be selected separately for each.
Only the noise error pays for all locations. The geometry hypothesis
is required solely on the reachable set. -/
theorem sum_locations (k B K : ℕ) (w : Site) (L : Finset Site)
    (F : Site → C(Config n, ℝ)) (S Y : Site → Set (Config n)) (v : Site → Config n)
    (ha : 0 < a) {u : ℝ} (hu : ∀ i ∈ r, u ≤ i.2)
    (hw : ∀ i ∈ L, Window β r₀ a t R n r z (F i) (S i))
    (hm : ∀ i ∈ L, MeasurableSet (Y i))
    (hs : ∀ i ∈ L, ∀ V ∈ S i, V ∈ Y i →
      ∃ (x y b : ℕ → Site) (d h : ℕ → ℝ) (C A δ ε : ℝ),
      Evolution k B r.length x y b d h C A ε ∧ Margin A δ ε K ∧
      δ*A^4 < CenteredDefect.size C (d r.length) (h r.length) ∧ b 0 = i ∧ b r.length = w) :
    (∑ i ∈ L, event (region R z) (F i) (Y i) (v i) /
      mass (region R z) (evolve β n (r ++ r₀)) (v i)) ≤
      ((allowance k B K : ℝ) + #L * (r.length * loss R u t)) * a := by
  rw [← div_le_iff₀ ha, Finset.sum_div]
  refine CenteredDefect.summed_survival k B r.length K w L _
    (by unfold loss toll; positivity) ?_ ?_
  · intro i hi
    rw [div_le_iff₀ ha,one_mul]
    exact (hw i hi).total _ _
  · intro i hi hh
    by_cases hd : Disjoint (S i) (Y i)
    · exact (hh.not_ge ((div_le_iff₀ ha).mpr ((hw i hi).miss ha.le (hm i hi) hd _ hu))).elim
    obtain ⟨V,hV,hY⟩ := Set.not_disjoint_iff.mp hd
    exact hs i hi V hV hY

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior
