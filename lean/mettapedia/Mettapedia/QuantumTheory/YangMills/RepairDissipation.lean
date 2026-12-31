import Mettapedia.QuantumTheory.YangMills.RepairReserve

/-!
# Dissipation of the full cubic curvature

A minimizing cover has to earn its price. Each isolated center away
from any replacement therefore has a large face. Its quiet annulus
test must have failed, giving an exposed witness. Counting them bounds
all covered cubic terms as well as the exposed ones.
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
open Mettapedia.Combinatorics.PolymerGas
open CoverBox (box crowded)
open CoverBox.Packing (Budget)

variable {n : Axis → ℕ} {o x y z : Box n} {U W : Field (Box n) SU2}
    {m r R k l : ℕ} {θ : ℝ} {S Z : Finset (Box n)} {q : Budget}

theorem near_symmetric {a b d : ℕ} (h : a+b ≤ d)
    (hx : x ∈ box a z) (hy : y ∈ box b x) : z ∈ box d y :=
  CoverBox.mono h y (CoverBox.symm (CoverBox.add hx hy))

theorem far_boxes {a b d : ℕ} (h : a+b ≤ d) (hx : x ∈ box a z)
    (hz : z ∉ S.biUnion (box d)) : x ∉ S.biUnion (box b) := by
  intro hh
  obtain ⟨y,hy,hxy⟩ := mem_biUnion.mp hh
  exact hz (mem_biUnion.mpr ⟨y,hy,near_symmetric h hx (CoverBox.symm hxy)⟩)

variable [∀ i, NeZero (n i)]

theorem far_center {a b p : ℕ} (h : a+p ≤ l)
    (hz : z ∈ Z) (hc : z ∉ crowded l Z) (hx : x ∈ box p z)
    (hy : y ∈ box a z) {w : Box n} (hw : w ∈ box b y)
    (hs : p+p+b ≤ r) (ho : w ∉ box r x) :
    y ∈ CoverBox.outside p univ Z := by
  refine CoverBox.mem_outside.mpr ⟨mem_univ _,?_⟩
  intro u hu hi
  by_cases he : z = u
  · subst u
    have hj := CoverBox.add (CoverBox.symm hx) hi
    have hv := CoverBox.add hj hw
    exact ho (CoverBox.mono hs _ hv)
  · have hh := CoverBox.mono h z (CoverBox.add hy (CoverBox.symm hi))
    exact hc (mem_filter.mpr ⟨hz,u,hu,he,hh⟩)

variable {H I P : Finset (Box n)}

theorem strong_site (ht : 16*15^4*θ^2 < q.base)
    (he : budget k q W H = q.expense (2*k+1) 7 H (Exchange.density k W) Z)
    (hz : z ∈ Z) :
    ∃ x ∈ box 7 z, ∃ i j, θ ≤ front W x i j := by
  have hh := q.supported (2*k+1) 7 (density_nn k W) he hz
  replace hh := hh.trans (sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun x _ _ => density_nn k W x))
  by_contra! h
  have hb (x) (hx : x ∈ box 7 z) : density k W x ≤ 16 * θ^2 := by
    refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ =>
      (corrected_le k (front_nn _ _ _ _)).trans
        (pow_le_pow_left₀ (front_nn _ _ _ _) (h x hx i j).le 2)) ?_
    norm_num [Axis]
    linarith
  have hu := sum_le_sum hb
  rw [sum_const,nsmul_eq_mul] at hu
  have hc : ((box 7 z).card : ℝ) ≤ 15^4 := by exact_mod_cast CoverBox.card 7 z
  have hnn : 0 ≤ 16*θ^2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have hq := mul_le_mul_of_nonneg_right hc hnn
  have he' : (15:ℝ)^4 * (16 * θ^2) = 16*15^4*θ^2 := by ring
  exact ht.not_ge (hh.trans (hu.trans (hq.trans_eq he')))

namespace Test

variable {T : Test} {A : Box n → Bool} {rank : Box n ↪ ℕ} {p : Box n → Hypercubic4}

theorem witness (hp : T.prob U A ≠ 0)
    (hinner : 16 ≤ T.inner) (hl : T.outer+R+20 ≤ l)
    (ht : 16*15^4*T.θ^2 < q.base)
    (he : budget k q W H = q.expense (2*k+1) 7 H (Exchange.density k W) Z)
    (hW : W = LocalAxes.assemble m R (T.chosen rank A) p U)
    (hH : box l z ⊆ H) (hz : z ∈ Z) (hc : z ∉ crowded l Z)
    (hfar : z ∉ (T.chosen rank A).biUnion (box l)) :
    z ∈ (peaks W (CoverBox.outside 7 H Z) (T.ε/2)).biUnion (box l) := by
  obtain ⟨x,hx,i,j,hij⟩ := strong_site ht he hz
  have hg (y : Box n) (hy : y ∈ box (7+T.outer+2) z) (a b : Axis) :
      front W y a b = front U y a b := by
    rw [hW]
    exact front_off a b (far_boxes (by omega) hy hfar)
  have he' := hg x (CoverBox.mono (by omega) _ hx) i j
  have hp' : T.θ ≤ peak U x := (hij.trans_eq he').trans
    (curve_le_peak U x (i,false) (j,false))
  rcases repair_dichotomy rank hp hp' with ⟨y,hy,hy'⟩|⟨w,hw,hw'⟩
  · have := T.wide
    exact (hfar (mem_biUnion.mpr ⟨y,hy,near_symmetric (by omega) hx hy'⟩)).elim
  obtain ⟨hwo,hwi⟩ := mem_sdiff.mp hw
  obtain ⟨y,hy,a,b,hy'⟩ := positive_peak U w
  have hzy := CoverBox.add (CoverBox.add hx hwo) hy
  have hfree := far_center (by omega) hz hc hx hzy (CoverBox.symm hy) hinner hwi
  replace hfree : y ∈ CoverBox.outside 7 H Z := CoverBox.mem_outside.mpr
    ⟨hH (CoverBox.mono (by omega) z hzy),(CoverBox.mem_outside.mp hfree).2⟩
  rw [hy',← hg y hzy] at hw'
  exact mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨hfree,a,b,hw'.le⟩,
    CoverBox.mono (by omega) _ (CoverBox.symm hzy)⟩


end Test

def cubeCost (j : ℕ) := 128*(2*(j:ℝ)+1)^4

theorem cubeCost_pos (j : ℕ) : 0 < cubeCost j := by unfold cubeCost; positivity

omit [∀ i, NeZero (n i)] in
theorem cubic_cover (I : Finset (Box n)) (U W : Field (Box n) SU2) (G : Finset (Box n))
    (h : ∀ x ∈ I, x ∉ S.biUnion (box r) → x ∈ G ∧ ∀ i j, front U x i j = front W x i j) :
    faces U I 3 ≤ faces W G 3 + cubeCost r * #S := by
  let f (V : Field (Box n) SU2) (x) := ∑ i, ∑ j, (front V x i j)^3
  have hn (V : Field (Box n) SU2) (x) : 0 ≤ f V x := sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => pow_nonneg (front_nn _ _ _ _) _
  have hb (x) : f U x ≤ 128 := by
    refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ =>
      pow_le_pow_left₀ (front_nn U x i j) (front_le U x i j) 3) ?_
    norm_num [Axis]
  let D := S.biUnion (box r)
  have he : (∑ x ∈ D, f U x) ≤ cubeCost r * #S := by
    refine (sum_le_sum (s := D) fun x _ => hb x).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have hc : (#D:ℝ) ≤ #S * (2*(r:ℝ)+1)^4 := by exact_mod_cast covered_card r S
    unfold cubeCost
    linarith only [hc]
  have hs : I \ D ⊆ G := fun x hx => (h x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2).1
  have hu : ∑ x ∈ I \ D, f U x = ∑ x ∈ I \ D, f W x := by
    exact sum_congr rfl fun x hx => by
      simp only [f,(h x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2).2]
  rw [faces,faces,reorder,reorder]
  change ∑ x ∈ I, f U x ≤ ∑ x ∈ G, f W x + _
  have hadd : I \ D = I \ (I ∩ D) := by ext; simp
  rw [← sum_sdiff (show I ∩ D ⊆ I from inter_subset_left),← hadd,hu]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => hn W x))
    ((sum_le_sum_of_subset_of_nonneg inter_subset_right (fun x _ _ => hn U x)).trans he)

namespace Test

variable {T : Test} {A : Box n → Bool} {rank : Box n ↪ ℕ} {p : Box n → Hypercubic4}

/-- The core needs a fixed collar, whether or not its boundary has
small curvature. Only representatives touching the larger region count. -/
theorem covered_power (hp : T.prob U A ≠ 0)
    (hinner : 16 ≤ T.inner) (hl : T.outer+R+20 ≤ l)
    (ht : 16*15^4*T.θ^2 < q.base)
    (he : budget k q W H = q.expense (2*k+1) 7 H (Exchange.density k W) Z)
    (hW : W = LocalAxes.assemble m R (T.chosen rank A) p U)
    (hI : ∀ x ∈ I, box (l+7) x ⊆ H)
    (hnear : ∀ x ∈ H, ∀ o ∈ T.chosen rank A, o ∈ box (R+2) x → o ∈ S) :
    faces U I 3 ≤ faces W (CoverBox.outside 7 H Z) 3 +
      cubeCost (l+7) * ((#S : ℝ) + #(crowded l Z) +
      #(peaks W (CoverBox.outside 7 H Z) (T.ε/2))) := by
  let Y := crowded l Z
  let D := peaks W (CoverBox.outside 7 H Z) (T.ε/2)
  let B := S ∪ Y ∪ D
  have hc : (#B : ℝ) ≤ (#S : ℝ) + #Y + #D := by
    exact_mod_cast (card_union_le (S ∪ Y) D).trans
      (Nat.add_le_add_right (card_union_le S Y) _)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (cubeCost_pos _).le))
  apply cubic_cover
  intro x hxi hx
  have hxh := hI x hxi (CoverBox.center _ _)
  constructor
  · refine CoverBox.mem_outside.mpr ⟨hxh,?_⟩
    intro z hz
    refine fun (hzx : x ∈ box 7 z) => ?_
    have hxz := @CoverBox.symm 4 n 7 z x hzx
    have hh : box l z ⊆ H := by
      intro y hy
      have hyx := CoverBox.add hxz hy
      rw [Nat.add_comm] at hyx
      exact hI x hxi hyx
    have hz' : z ∉ B.biUnion (box l) :=
      far_boxes (a := 7) (b := l) (d := l+7) (by omega) hxz hx
    apply hz'
    by_cases hc : z ∈ crowded l Z
    · exact mem_biUnion.mpr ⟨z,mem_union_left _ (mem_union_right _ hc),CoverBox.center _ _⟩
    by_cases hf : z ∈ (T.chosen rank A).biUnion (box l)
    · obtain ⟨y,hy,hy'⟩ := mem_biUnion.mp hf
      have hyh := hh (CoverBox.symm hy')
      have hys := hnear y hyh y hy (CoverBox.center _ _)
      exact mem_biUnion.mpr ⟨y,mem_union_left _ (mem_union_left _ hys),hy'⟩
    obtain ⟨y,hy,hy'⟩ := mem_biUnion.mp (witness hp hinner hl ht he hW hh hz hc hf)
    exact mem_biUnion.mpr ⟨y,mem_union_right _ hy,hy'⟩
  · intro i j
    rw [hW]
    symm
    apply front_off
    intro hv
    obtain ⟨o,ho,hxo⟩ := mem_biUnion.mp hv
    have hos := hnear x hxh o ho (CoverBox.symm hxo)
    exact hx (mem_biUnion.mpr ⟨o,mem_union_left _ (mem_union_left _ hos),
      CoverBox.mono (by omega) _ hxo⟩)

def rate (T : Test) (q : Budget) (l : ℕ) :=
  min (min 1 (T.payment q)) (min (q.unit/2) ((T.ε/2)^3)) / (1 + cubeCost (l+7))

theorem rate_pos (T : Test) (hq : 0 < q.base) (hu : 0 < q.unit) (l : ℕ) :
    0 < T.rate q l := by
  have hc := cubeCost_pos (l+7)
  have he := T.pos
  have hd := T.payment_pos hq
  unfold rate
  positivity

private theorem scale_cost {x f c y d α u e M : ℝ} (hf : 0 ≤ f)
    (hc : 0 ≤ c) (hy : 0 ≤ y) (hd : 0 ≤ d) (ha : 0 ≤ α) (hu : 0 ≤ u) (he : 0 ≤ e)
    (hm : 0 < M) (hx : x ≤ f + M * (c+y+d)) (hp : e*d ≤ f) :
    min (min 1 α) (min u e) / (1+M) * (x+c) ≤ f + u*y + α*c := by
  let v := min (min 1 α) (min u e)
  have hv : 0 ≤ v := by unfold v; positivity
  have hv1 : v ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hva : v ≤ α := (min_le_left _ _).trans (min_le_right _ _)
  have hvu : v ≤ u := (min_le_right _ _).trans (min_le_left _ _)
  have hve : v ≤ e := (min_le_right _ _).trans (min_le_right _ _)
  have hvf := mul_le_of_le_one_left hf hv1
  have hvc := mul_le_mul_of_nonneg_right hva hc
  have hvy := mul_le_mul_of_nonneg_right hvu hy
  have hvd := (mul_le_mul_of_nonneg_right hve hd).trans hp
  have hvm : v * (c+y+d) ≤ f + u*y + α*c := by linarith only [hvc,hvy,hvd]
  rw [div_mul_eq_mul_div]
  refine (div_le_iff₀ (by positivity : 0 < 1+M)).mpr ?_
  change v * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left hx hv, hvf, hvc,
    mul_le_mul_of_nonneg_left hvm hm.le,mul_nonneg hu hy]

/-- Charge every core face, including those inside optimizing boxes,
against the reserve of the surrounding region. -/
theorem local_cost (hp : T.prob U A ≠ 0) (hr : T.inner ≤ R)
    (hm : R + 18 ≤ m) (hw : 2*m ≤ T.outer) (hn : ∀ i, 2*m < n i)
    (hinner : 16 ≤ T.inner) (hl : T.outer+R+20 ≤ l)
    (ht : 16*15^4*T.θ^2 < q.base)
    (hq : q.base ≤ 1) (hcut : shellCostSq m * T.ε^2 ≤ T.payment q)
    (hW : W = LocalAxes.assemble m R (T.chosen rank A) p U)
    (hI : ∀ x ∈ I, box (l+7) x ⊆ H)
    (hH : H ⊆ P) (hs : S.biUnion (box 2) ⊆ P)
    (hC : S ⊆ T.chosen rank A)
    (hnear : ∀ x ∈ H, ∀ o ∈ T.chosen rank A, o ∈ box (R+2) x → o ∈ S) (k : ℕ) :
    budget k q W H + T.rate q l * (faces U I 3 + #S) ≤
      budget k q U P + saving k l q W H := by
  obtain ⟨Z,hz⟩ := q.optimal (2*k+1) 7 H (Exchange.density k W)
  have hc := covered_power hp hinner hl ht hz hW hI hnear
  have hh := saving_ge q W H (l := l) hz
  have hbp : 0 < q.base := lt_of_le_of_lt (by positivity) ht
  have he := scale_cost (faces_nn _ _ 3) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (T.payment_pos hbp).le (div_nonneg q.unit_nonneg (by norm_num : (0:ℝ) ≤ 2))
    (by have := T.pos; positivity) (cubeCost_pos (l+7)) hc
    (peak_count _ W (div_nonneg T.pos.le (by norm_num : (0:ℝ) ≤ 2)) 3)
  have h := drop_on (p := p) k hp hr hm hw hn hq hcut hH hs hC hnear
  rw [← hW] at h
  unfold rate
  linarith only [h,hh,he]

end Test

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge
