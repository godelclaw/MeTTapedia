import Mettapedia.ProbabilityTheory.FiniteWitnesses
import Mettapedia.Combinatorics.PolymerGas.CoverSeparation
import Mettapedia.QuantumTheory.YangMills.RepairAssembly
import Mettapedia.QuantumTheory.YangMills.RepairPropagation

/-!
# A definite drop in the optimized curvature reserve under repair

A large face can be charged even if the optimizing cover has removed
it. Leave a collar between its sites and the unchanged exterior and
use the two-region lower bound. Independently estimate the expense
of adding the replaced region back.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge

open CenteredConnectors CenteredWords SU2CenteredBlock CenteredTileBound
open CenteredTileBound.Exchange
open SU2WilsonBlockPilot (SU2)
open V14HypercubicFDCensus (Hypercubic4)
open LocalAxes
open WilsonPathDispersion (Letter back)
open SU2WilsonCoordinates (quaternion_one norm_quaternion_sub_one_sq)
open Mettapedia.Combinatorics.PolymerGas
open CoverBox (box)
open CoverBox.Packing (Budget)

variable {n : Axis → ℕ} {o x y : Box n} {U : Field (Box n) SU2}
    {m r R k : ℕ} {θ : ℝ} {S : Finset (Box n)}

theorem positive_neighbor (x : Box n) (i : Axis) :
    x + unit n i ∈ box 1 x ∧ x - unit n i ∈ box 1 x := by
  constructor
  · exact CoverBox.mem_box.mpr ⟨fun j => if j = i then 1 else 0,
      fun j => by by_cases h : j = i <;> simp [h], fun j => by simp [unit]⟩
  · exact CoverBox.mem_box.mpr ⟨fun j => if j = i then -1 else 0,
      fun j => by by_cases h : j = i <;> simp [h],
      fun j => by by_cases h : j = i <;> simp [unit,sub_eq_add_neg,h]⟩

theorem positive_peak (U : Field (Box n) SU2) (x : Box n) :
    ∃ y ∈ box 2 x, ∃ i j, peak U x = front U y i j := by
  have hh (z : Box n) (a b : Letter) :
      ∃ y ∈ box 1 z, curve (unit n) U z a b = curve (unit n) U y (a.1,false) b := by
    rcases a with ⟨i,_|_⟩
    · exact ⟨z,CoverBox.center _ _,rfl⟩
    refine ⟨_,(positive_neighbor z i).2,?_⟩
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [quaternion_one,norm_quaternion_sub_one_sq]
    have hb := face_back (unit n) U (z-unit n i) (i,false) b
    simpa [delta,back] using congrArg (fun w : ℝ => 2*w) hb
  have hs (z : Box n) (a b : Letter) :
      curve (unit n) U z a b = curve (unit n) U z b a := by
    rw [← unit_rect,← unit_rect,swap]
  obtain ⟨⟨a,b⟩,_,he⟩ := exists_mem_eq_sup' univ_nonempty
    (fun p : Letter × Letter => curve (unit n) U x p.1 p.2)
  change peak U x = curve (unit n) U x a b at he
  obtain ⟨u,hu,ha⟩ := hh x a b
  obtain ⟨v,hv,hb⟩ := hh u b (a.1,false)
  have hm := CoverBox.add hu hv
  rw [show (1:ℕ)+1=2 by decide] at hm
  refine ⟨v,hm,a.1,b.1,?_⟩
  rw [he,ha,hs u,hb,hs v]
  rfl

/-- All four links of a square whose base misses the enlarged holes
are original links. -/
theorem front_off {p : Box n → Hypercubic4} (i j : Axis)
    (hx : x ∉ S.biUnion (box (R+2))) :
    front (assemble m R S p U) x i j = front U x i j := by
  have he (z : Box n) (a : Axis) (hz : z ∈ box 1 x) :
      assemble m R S p U (z,a) = U (z,a) := by
    have ha (v : Box n) (hv : v ∈ box 2 x) (o) (ho : o ∈ S) : v ∉ box R o :=
      fun h => hx (mem_biUnion.mpr ⟨o,ho,CoverBox.add h (CoverBox.symm hv)⟩)
    have hb := CoverBox.add hz (positive_neighbor z a).1
    rw [show (1:ℕ)+1=2 by decide] at hb
    unfold assemble LocalAxes.edge
    apply dite_eq_right
    rintro ⟨o,ho⟩
    obtain ⟨hos,_,_,hv⟩ := mem_filter.mp ho
    exact hv.elim (ha z (CoverBox.mono (by decide : 1 ≤ 2) x hz) o hos) (ha _ hb o hos)
  simp only [front,← unit_rect, rect,run,CenteredWords.read,delta,lengthVec,
    Bool.false_eq_true,↓reduceIte,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [he x i (CoverBox.center _ _),he _ j (positive_neighbor x i).1,
      he x j (CoverBox.center _ _),he _ i (positive_neighbor x j).1]

def peaks (U : Field (Box n) SU2) (S : Finset (Box n)) (θ : ℝ) :=
  S.filter fun x => ∃ i j, θ ≤ front U x i j

theorem peak_count (S : Finset (Box n)) (U : Field (Box n) SU2) (hθ : 0 ≤ θ)
    (p : ℕ) : θ^p * (peaks U S θ).card ≤ faces U S p := by
  rw [faces,reorder,mul_comm,← nsmul_eq_mul,← sum_const]
  let a := fun x => ∑ i, ∑ j, (front U x i j)^p
  have ha (x) : 0 ≤ a x := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    pow_nonneg (front_nn _ _ _ _) _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show peaks U S θ ⊆ S from
    filter_subset _ _) (fun x _ _ => ha x))
  refine sum_le_sum fun x hx => ?_
  obtain ⟨i,j,h⟩ := (mem_filter.mp hx).2
  refine (pow_le_pow_left₀ hθ h _).trans ?_
  refine (single_le_sum (f := fun b => (front U x i b)^p)
    (fun _ _ => pow_nonneg (front_nn _ _ _ _) _) (mem_univ j)).trans ?_
  exact single_le_sum (f := fun i => ∑ j, (front U x i j)^p)
    (fun _ _ => sum_nonneg fun _ _ => pow_nonneg (front_nn _ _ _ _) _) (mem_univ i)

theorem covered_card (r : ℕ) (S : Finset (Box n)) : (S.biUnion (box r)).card ≤
    S.card * (2*r+1)^4 := card_biUnion_le_card_mul S (box r) _ (fun _ _ => CoverBox.card _ _)

theorem triggered_on (T : Test) [∀ i, NeZero (n i)]
    {rank : Box n ↪ ℕ} {A : Box n → Bool} (hp : T.prob U A ≠ 0)
    (hc : S ⊆ T.chosen rank A) :
    (T.θ/2)^2 * #S ≤
      5^4 * faces U (S.biUnion (box 2)) 2 := by
  let C := S
  let D := C.biUnion (box 2)
  have he : C ⊆ (peaks U D (T.θ/2)).biUnion (box 2) := by
    intro x hx
    obtain ⟨y,hy,i,j,h⟩ := positive_peak U x
    have hl := (Test.checked hp (Test.mem_chosen.mp (hc hx)).1).1
    rw [h] at hl
    have hh : y ∈ peaks U D (T.θ/2) := mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨x,hx,hy⟩,i,j,hl.le⟩
    exact mem_biUnion.mpr ⟨y,hh,CoverBox.symm hy⟩
  have hc : (#C : ℝ) ≤ #(peaks U D (T.θ/2)) * (5:ℝ)^4 := by
    exact_mod_cast (card_le_card he).trans (covered_card 2 _)
  have h := peak_count D U (div_nonneg T.θ_pos.le (by norm_num : (0:ℝ) ≤ 2)) 2
  change _ * (#C:ℝ) ≤ 5^4 * faces U D 2
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg (T.θ/2)), h]

theorem apart_boxes {a b d : ℕ} (h : a+b ≤ d)
    (hx : x ∉ S.biUnion (box d)) (hy : y ∈ S.biUnion (box a)) : y ∉ box b x := by
  intro hxy
  obtain ⟨z,hz,hzy⟩ := mem_biUnion.mp hy
  exact hx (mem_biUnion.mpr ⟨z,hz,CoverBox.mono h z (CoverBox.add hzy (CoverBox.symm hxy))⟩)

variable [∀ i, NeZero (n i)] {q : Budget} {W : Field (Box n) SU2}

/-- The outer estimate only needs a gap between the unchanged bases
and the witnesses. The changed links can be arbitrary in between. -/
theorem patch_comparison (k : ℕ) (R : ℕ) (q : Budget) (hq : q.base ≤ 1)
    {H P : Finset (Box n)} (hp : H ⊆ P) (hs : S.biUnion (box 2) ⊆ P)
    (he : ∀ x ∈ H, x ∉ S.biUnion (box (R+16)) →
      ∀ i j, front W x i j = front U x i j) :
    budget k q W H + ratio q * faces U (S.biUnion (box 2)) 2 / 2 ≤
      budget k q U P + energy k W (S.biUnion (box (R+16))) := by
  let A := H \ S.biUnion (box (R+16))
  let D := S.biUnion (box 2)
  have hc : ∀ x ∈ A, ∀ y ∈ D, y ∉ box (7+7) x := by
    exact fun _ hx _ hy => apart_boxes (show 2+(7+7) ≤ R+16 by omega) (mem_sdiff.mp hx).2 hy
  have ha : A ⊆ P := sdiff_subset.trans hp
  have hg (x) (hx : x ∈ A) : density k W x = density k U x := by
    simp only [density,he x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2]
  have hi : H \ A ⊆ S.biUnion (box (R+16)) := by
    intro x hx
    by_contra hn
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,hn⟩)
  have hu := q.extend (2*k+1) 7 (H := H) (density_nn k W) hg
  have hl := q.separated (2*k+1) 7 (density_nn k U) ha hs hc
  have hh := budget_lower q U D hq k
  have ht := sum_le_sum_of_subset_of_nonneg hi (fun x _ _ => density_nn k W x)
  unfold budget at hh ⊢
  unfold energy
  dsimp only [D] at hh
  linarith only [hu,hl,hh,ht]

namespace Test

open Mettapedia.ProbabilityTheory.FiniteWitnesses (sum_biUnion_le_of_nonneg)

variable {T : Test} {A : Box n → Bool} {rank : Box n ↪ ℕ} {p : Box n → Hypercubic4}

theorem changed_cost (k : ℕ) (hp : T.prob U A ≠ 0) (hr : T.inner ≤ R)
    (hm : R + 18 ≤ m) (hw : 2*m ≤ T.outer) (hn : ∀ i, 2*m < n i)
    (hc : S ⊆ T.chosen rank A) :
    energy k (assemble m R (T.chosen rank A) p U) (S.biUnion (box (R+16))) ≤
      #S * (shellCostSq m * T.ε^2) := by
  let W := assemble m R (T.chosen rank A) p U
  refine (sum_biUnion_le_of_nonneg S (box (R+16)) _ (density_nn k W)).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun o ho => ?_
  exact (energy_sandwich W _ k).2.trans
    (small_box (assembled_control hp (hc ho) hr (by omega) hw hn p)
      (show R+16+2 ≤ m by omega) (Subset.refl _))

def payment (T : Test) (q : Budget) := ratio q * (T.θ/2)^2 / (4*5^4)

theorem payment_pos (T : Test) (hq : 0 < q.base) : 0 < T.payment q := by
  have := T.θ_pos
  have := ratio_pos hq
  unfold payment
  positivity

/-- Use only the representatives needed on a region, keeping the
actual replacement at all the other sites. -/
theorem drop_on (k : ℕ) (hp : T.prob U A ≠ 0) (hr : T.inner ≤ R)
    (hm : R + 18 ≤ m) (hw : 2*m ≤ T.outer) (hn : ∀ i, 2*m < n i)
    (hq : q.base ≤ 1) (hcut : shellCostSq m * T.ε^2 ≤ T.payment q)
    {H P : Finset (Box n)} (hH : H ⊆ P) (hs : S.biUnion (box 2) ⊆ P)
    (hC : S ⊆ T.chosen rank A)
    (hnear : ∀ x ∈ H, ∀ o ∈ T.chosen rank A, o ∈ box (R+2) x → o ∈ S) :
    budget k q (assemble m R (T.chosen rank A) p U) H +
      T.payment q * #S ≤ budget k q U P := by
  let W := assemble m R (T.chosen rank A) p U
  have he (x) (hx : x ∈ H) (ho : x ∉ S.biUnion (box (R+16)))
      (i j : Axis) : front W x i j = front U x i j := by
    apply front_off
    intro hh
    obtain ⟨o,ht,hxo⟩ := mem_biUnion.mp hh
    exact ho (mem_biUnion.mpr ⟨o,hnear x hx o ht (CoverBox.symm hxo),
      CoverBox.mono (by omega) _ hxo⟩)
  have hh := patch_comparison k R q hq hH hs he
  have hc := (changed_cost (p := p) k hp hr hm hw hn hC).trans
    (mul_le_mul_of_nonneg_left hcut (Nat.cast_nonneg _))
  have hl := mul_le_mul_of_nonneg_left (triggered_on T hp hC)
    (show 0 ≤ ratio q from div_nonneg q.nonneg (by norm_num))
  dsimp only [W,payment] at hh hc hl ⊢
  linarith only [hh,hc,hl]

end Test

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge
