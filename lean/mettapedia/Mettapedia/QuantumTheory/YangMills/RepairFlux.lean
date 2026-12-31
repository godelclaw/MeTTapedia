import Mettapedia.QuantumTheory.YangMills.RepairSource

/-!
# Local cubic dissipation with a measured boundary term

Both the input and output windows are arbitrary. Charge a local source
against the energy entering from their collar. The noise only runs over
output links of the selected plaquettes. This also covers a window
first opened at an intermediate scale.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme

open CenteredConnectors CenteredWords SU2CenteredBlock CenteredTileBound
open CenteredTileBound.Exchange
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas
open CoverBox (box)

variable {k : ℕ} (D : Scheme k) {n : Axis → ℕ} [∀ i, NeZero (n i)]
    (I : Finset (Box (dilate k n))) (G : Finset (Box n))

def buffer := I.biUnion (box (D.l+7)) ∪ parents k G

def guard := (D.buffer I G).biUnion (box (D.R+4))

def near := (D.guard ∅ G).biUnion (box 14)

/-- Only the output determines the possible suppliers on the
immediately preceding lattice. -/
def incoming (test : Bool) :=
  if test then D.guard (D.near G) G else parents k G

def recovered (U : Field (Box (dilate k n)) SU2) :=
  D.coefficient/2 * faces U (D.near G) 3 + ratio D.q/4 * faces U (I \ D.near G) 2

/-- The window charge is measured on the unmodified links. -/
def flux (test : Bool) (U : Field (Box (dilate k n)) SU2) :=
  (if test then D.recovered I G U else 0) - faces U (D.incoming G test \ I) 2

theorem enlarge (U : Field (Box (dilate k n)) SU2) (P : Finset (Box (dilate k n))) :
    budget k D.q U P ≤ budget k D.q U I + faces U (P \ I) 2 := by
  have hh := D.q.extend (2*k+1) 7 (H := P) (A := I) (f := Exchange.density k U)
    (density_nn k U) (fun _ _ => rfl)
  exact hh.trans (add_le_add le_rfl (energy_sandwich U _ k).2)

theorem guarded (hn : ∀ i, 2*D.m < dilate k n i)
    (choice : Test.Draw (dilate k n)) (A : Box (dilate k n) → Bool)
    (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)
    (hp : D.T.prob U A ≠ 0) :
    budget k D.q V G + D.coefficient * faces U I 3 ≤
      budget k D.q U (D.guard I G) + noisePrice k * patchNoise k n (D.replaced choice A U) V G := by
  let W := D.replaced choice A U
  let H := D.buffer I G
  let P := D.guard I G
  let S := D.T.chosen (Test.priority choice) A ∩ H.biUnion (box (D.R+2))
  have hi (x) (hx : x ∈ I) : box (D.l+7) x ⊆ H :=
    fun _ hy => mem_union_left _ (mem_biUnion.mpr ⟨x,hx,hy⟩)
  have ht : H ⊆ P := fun x hx => mem_biUnion.mpr ⟨x,hx,CoverBox.center _ _⟩
  have hs : S.biUnion (box 2) ⊆ P := by
    intro x hx
    obtain ⟨o,ho,hxo⟩ := mem_biUnion.mp hx
    obtain ⟨y,hy,hoy⟩ := mem_biUnion.mp (mem_inter.mp ho).2
    have hyx := @CoverBox.add 4 (dilate k n) (D.R+2) 2 y o x hoy hxo
    rw [show D.R+2+2 = D.R+4 by omega] at hyx
    exact mem_biUnion.mpr ⟨y,hy,hyx⟩
  have he := D.T.local_cost (rank := Test.priority choice) (p := choice.2) (W := W)
    hp D.fill D.collar D.separate hn D.inner D.crowd D.paid D.base_le D.cut rfl
    hi ht hs inter_subset_left
    (fun x hx o ho hox => mem_inter.mpr ⟨ho,mem_biUnion.mpr ⟨x,hx,hox⟩⟩) k
  have hb := budget_step D.q D.q V G W H D.odd D.small
    (follows_self _) D.deep (fun x hx _ hy => mem_union_right _ (parents_include k G x hx hy))
  change budget k D.q W H + D.coefficient * (faces U I 3 + #S) ≤ _ at he
  change budget k D.q V G + D.coefficient * faces U I 3 ≤
    budget k D.q U P + noisePrice k * patchNoise k n W V G
  linarith only [he,hb,
    mul_nonneg D.coefficient_pos.le (Nat.cast_nonneg (α := ℝ) S.card)]

/-- Use the same draw twice. A narrow comparison frees the quadratic
energy of the exits. A wide one pays every cubic in the inner region. -/
theorem repair_flux (hn : ∀ i, 2*D.m < dilate k n i)
    (choice : Test.Draw (dilate k n)) (A : Box (dilate k n) → Bool)
    (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)
    (hp : D.T.prob U A ≠ 0) :
    budget k D.q V G + D.flux I G true U ≤
      budget k D.q U I + noisePrice k * patchNoise k n (D.replaced choice A U) V G := by
  let P := D.guard (D.near G) G
  let L := D.guard ∅ G
  let J := D.near G
  have hL : L ⊆ P := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨y,mem_union_right _ (by simpa [buffer] using hy),hxy⟩
  have hs : ∀ x ∈ L, ∀ y ∈ I \ J, y ∉ box (7+7) x :=
    fun x hx y hy h => (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨x,hx,h⟩)
  have hc : budget k D.q U L + budget k D.q U (I \ J)/2 ≤ budget k D.q U (P ∪ I) :=
    D.q.separated (2*k+1) 7 (density_nn k U)
      (hL.trans subset_union_left) (sdiff_subset.trans subset_union_right) hs
  have hq := budget_lower D.q U (I \ J) D.base_le k
  have hv := D.enlarge I U (P ∪ I)
  rw [show (P ∪ I) \ I = P \ I by ext; simp; tauto] at hv
  have h0 := D.guarded ∅ G hn choice A U V hp
  have h1 := D.guarded J G hn choice A U V hp
  change budget k D.q V G + (D.coefficient/2 * faces U J 3 +
    ratio D.q/4 * faces U (I \ J) 2 - faces U (P \ I) 2) ≤ _
  dsimp only [L,J,P] at *
  linarith only [h0,h1,hc,hv,hq,D.enlarge I U (D.guard (D.near G) G),
    mul_nonneg D.coefficient_pos.le (faces_nn U ∅ 3)]

def localRate := min (D.coefficient/2) (ratio D.q/16)

theorem localRate_pos : 0 < D.localRate := by
  have h1 := D.coefficient_pos
  have h2 := ratio_pos D.base_pos
  unfold localRate
  positivity

omit [∀ i, NeZero (n i)] in
theorem recovered_ge (U : Field (Box (dilate k n)) SU2) :
    D.localRate * faces U I 3 ≤ D.recovered I G U := by
  let J := D.near G
  have hh : faces U I 3 ≤ faces U J 3 + faces U (I \ J) 3 := by
    rw [faces,faces,faces,reorder,reorder,reorder]
    have hi : I ⊆ J ∪ (I \ J) := by
      intro x hx
      by_cases h : x ∈ J
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)
    have hd : Disjoint J (I \ J) :=
      disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
    rw [← sum_union hd]
    exact sum_le_sum_of_subset_of_nonneg hi (fun x _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => pow_nonneg (front_nn _ _ _ _) _)
  have hq : faces U (I \ J) 3 ≤ 4 * faces U (I \ J) 2 :=
    (cubic_le U k _).trans (mul_le_mul_of_nonneg_left (energy_sandwich U _ k).2 (by norm_num))
  refine (mul_le_mul_of_nonneg_left hh D.localRate_pos.le).trans ?_
  rw [mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (faces_nn _ _ _)) ?_
  have hi : D.localRate ≤ ratio D.q / 16 := min_le_right _ _
  linarith only [mul_le_mul_of_nonneg_left hq D.localRate_pos.le,
    mul_le_mul_of_nonneg_right hi (faces_nn U (I \ J) 2)]

theorem ordinary_flux (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2) :
    budget k D.q V G + D.flux I G false U ≤
      budget k D.q U I + noisePrice k * patchNoise k n U V G := by
  have hh := (le_add_of_nonneg_right (saving_nn D.q U (parents k G) k D.l)).trans
    (budget_step D.q D.q V G U (parents k G) D.odd D.small
      (follows_self _) D.deep (parents_include k G))
  change budget k D.q V G + (0 - faces U (parents k G \ I) 2) ≤ _
  linarith only [hh,D.enlarge I U (parents k G)]

variable {s t : ℝ} (F : C(Field (Box n) SU2,ℝ))

/-- The compensator charges the selected output links only. -/
def weighted (b : Bool) (choice : Test.Draw (dilate k n)) (s t : ℝ) :
    C(Field (Box (dilate k n)) SU2,ℝ) :=
  ⟨fun U => Real.exp (t * D.flux I G b U - logPrice G) * D.transfer F b choice s 0 U, by
    refine Continuous.mul ?_ (D.transfer F b choice s 0).continuous
    unfold flux recovered faces
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop⟩

theorem weighted_bound (ht : 0 ≤ t) (hs : t * noisePrice k ≤ s/4)
    (b : Bool) (choice : Test.Draw (dilate k n)) (hn : ∀ i, 2*D.m < dilate k n i)
    (hF : ∀ V, F V ≤ Real.exp (t * budget k D.q V G))
    (U : Field (Box (dilate k n)) SU2) :
    D.weighted I G F b choice s t U ≤ Real.exp (t * budget k D.q U I) := by
  let B := SU2CenteredBlock.rectangle k n
  let a := Real.exp (t * budget k D.q U I)
  have he (W : Field (Box (dilate k n)) SU2)
      (h : ∀ V, budget k D.q V G + D.flux I G b U ≤
        budget k D.q U I + noisePrice k * patchNoise k n W V G) :
      Real.exp (t * D.flux I G b U - logPrice G) * B.forward s F W ≤ a := by
    have hh : 0 ≤ s := by linarith only [hs,mul_nonneg ht (price_pos k).le]
    apply le_trans (conditional_tilt F W G hh
      (a := t * budget k D.q U I - logPrice G) ?_)
    · exact le_of_eq (by rw [sub_add_cancel])
    intro V
    refine (mul_le_mul_of_nonneg_left (hF V) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left (h V) ht, mul_le_mul_of_nonneg_right hs
      (noise_nn V G W)]
  cases b
  · exact he U (D.ordinary_flux I G U)
  · have hh : ∑ A, D.T.prob U A * a = a := by rw [← sum_mul,D.T.total,one_mul]
    refine le_trans ?_ hh.le
    simp only [weighted,transfer,↓reduceIte,ContinuousMap.coe_mk,zero_mul,Real.exp_zero,one_mul,
      mul_sum]
    refine sum_le_sum fun A _ => ?_
    rw [mul_left_comm]
    by_cases hp : D.T.prob U A = 0
    · simp [hp]
    exact mul_le_mul_of_nonneg_left (he _ fun V => D.repair_flux I G hn choice A U V hp)
      (D.T.prob_nonneg U A)

variable (test : ℕ → Bool)
    (window : ∀ a : Axis → ℕ, Finset (Box a))

/-- Each lattice has its own window, possibly empty. The windows are
fixed before integration. No nesting is necessary. -/
def track (t : ℝ) : (n : Axis → ℕ) → [∀ i, NeZero (n i)] → (r : List ℝ) →
    C(Field (Box n) SU2,ℝ) → C(Field (Box (periods n (schedule k r))) SU2,ℝ)
  | _, _, [], F => F
  | n, _, s::r, F => track t (dilate k n) r
      (drawAverage fun c => D.weighted (window (dilate k n)) (window n) F (test r.length) c s t)

theorem track_bound (ht : 0 ≤ t) (r : List ℝ) (hs : ∀ s ∈ r, t * noisePrice k ≤ s/4)
    (hn : ∀ i, 2*D.m < dilate k n i)
    (hF : ∀ V, F V ≤ Real.exp (t * budget k D.q V (window n)))
    (U : Field (Box (periods n (schedule k r))) SU2) :
    D.track test window t n r F U ≤
      Real.exp (t * budget k D.q U (window (periods n (schedule k r)))) := by
  induction r generalizing n with
  | nil => exact hF U
  | cons s r ih =>
    rw [track]
    have hn' (i) := lt_of_lt_of_le (hn i) (Nat.le_mul_of_pos_left (dilate k n i)
      (Nat.succ_pos (2*k)))
    exact ih _ (fun u hu => hs u (List.mem_cons_of_mem _ hu)) hn'
      (fun W => drawAverage_le fun c => D.weighted_bound _ _ F ht (hs s List.mem_cons_self) _ c hn hF W) U

def finalMark (G : Finset (Box n)) (t : ℝ) : C(Field (Box n) SU2,ℝ) :=
  ⟨fun V => Real.exp (t * ratio D.q * faces V G 2), by unfold faces; fun_prop⟩

/-- Starting with an empty window removes the entire initial cost,
uniformly even for deterministic initial fields. -/
theorem empty_start (ht : 0 ≤ t) (r : List ℝ) (hs : ∀ s ∈ r, t * noisePrice k ≤ s/4)
    (hn : ∀ i, 2*D.m < dilate k n i)
    (h0 : window (periods n (schedule k r)) = ∅)
    (U : Field (Box (periods n (schedule k r))) SU2) :
    D.track test window t n r (D.finalMark (window n) t) U ≤ 1 := by
  have hh (V) : D.finalMark (window n) t V ≤ Real.exp (t * budget k D.q V (window n)) := by
    apply Real.exp_le_exp.mpr
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (budget_lower D.q _ _ D.base_le k) ht
  refine le_trans (D.track_bound _ test window ht r hs hn hh U) ?_
  rw [h0,Real.exp_le_one_iff]
  apply mul_nonpos_of_nonneg_of_nonpos ht
  exact (budget_upper D.q U ∅ k).trans (by simp [faces])

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme
