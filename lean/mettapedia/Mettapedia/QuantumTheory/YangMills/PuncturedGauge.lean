import Mettapedia.QuantumTheory.YangMills.CenteredTileBound

/-!
# Gauge alignment outside a cubical hole in four dimensions

Work on a lift to the lattice. Construct axial gauges independently on
eight slabs of a rectangular shell. The upper slabs share a corner.
Align each lower slab at a corner with just its coordinate reversed.
Any two lower slabs can now be compared via a third, upper slab. All
estimates use open squares in their given order and a bi-invariant
distance, with no smallness requirement on the removed links.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge

open CenteredConnectors CenteredWords

variable {G : Type*} [Group G]

structure Invariant (d : G → G → ℝ) : Prop where
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z
  left : ∀ x y z, d (x * y) (x * z) = d y z
  right : ∀ x y z, d (x * z) (y * z) = d x y

def Control (d : G → G → ℝ) (U : Field Site G) (X : Set Site) (δ : ℝ) : Prop :=
  ∀ x i j, x ∈ X → x + basis i ∈ X → x + basis j ∈ X → x + basis i + basis j ∈ X →
    d (U (x,i) * U (x + basis i,j)) (U (x,j) * U (x + basis j,i)) ≤ δ

def Aligned (d : G → G → ℝ) (U : Field Site G) (X : Set Site) (g : Site → G)
    (ε : ℝ) : Prop :=
  ∀ x i, x ∈ X → x + basis i ∈ X → d (g x * U (x,i)) (g (x + basis i)) ≤ ε

variable {d : G → G → ℝ} {U : Field Site G} {X Y : Set Site}
  {δ ε : ℝ} {a b x y : Site} {i j : Axis}

theorem Control.mono (h : Control d U X δ) (hsub : Y ⊆ X) : Control d U Y δ :=
  fun x i j hx hi hj hij => h x i j (hsub hx) (hsub hi) (hsub hj) (hsub hij)

theorem add_at (x : Site) (i j : Axis) :
    (x + basis i) j = x j + if j = i then 1 else 0 := by
  by_cases h : j = i <;> simp [h,basis]

theorem le_step (x : Site) (i : Axis) : x ≤ x + basis i := by
  intro j
  change x j ≤ (x + basis i) j
  rw [add_at]; apply le_add_of_nonneg_right; split <;> norm_num

def height (a x : Site) : ℕ := (∑ i, (x i - a i)).toNat

theorem plus_one (z : Site) (i : Axis) :
    ∑ j, (z + basis i) j = (∑ j, z j) + 1 := by
  simp only [add_at,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

theorem next (a : Site) (hx : a ≤ x) (i : Axis) :
    height a (x + basis i) = height a x + 1 := by
  have hn : 0 ≤ ∑ j, (x j - a j) := sum_nonneg fun j _ => sub_nonneg.mpr (hx j)
  simp only [height,sum_sub_distrib,plus_one] at hn ⊢
  omega

theorem previous (i : Axis) (hy : x + basis i ≤ b) :
    height x b = height (x + basis i) b + 1 := by
  have hn : 0 ≤ ∑ j, (b j - (x + basis i) j) := sum_nonneg fun j _ => sub_nonneg.mpr (hy j)
  simp only [height,sum_sub_distrib,plus_one] at hn ⊢
  omega

private def raised (a x : Site) := univ.filter (fun i => a i < x i)

private theorem last_step (h : (raised a x).Nonempty) (hx : a ≤ x) :
    ∃ (y : Site) (i : Axis), a ≤ y ∧ x = y + basis i ∧ ∀ j, i < j → y j = a j := by
  let i := (raised a x).max' h
  have hi := (mem_filter.mp (max'_mem (raised a x) h)).2
  change a i < x i at hi
  refine ⟨x - basis i, i, ?_, (sub_add_cancel ..).symm, ?_⟩
  · intro j
    by_cases hj : j = i
    · simpa [hj,basis] using (show a i ≤ x i - 1 by omega)
    · simpa [hj,basis] using hx j
  · intro j hj
    have hu : x j ≤ a j := by
      by_contra! h'
      exact (not_le_of_gt hj) (le_max' (raised a x) j (mem_filter.mpr ⟨mem_univ _,h'⟩))
    simp [basis,hj.ne',le_antisymm hu (hx j)]

private theorem lower (hx : a ≤ x) (he : ¬ (raised a x).Nonempty) : x = a := by
  refine le_antisymm (fun i => ?_) hx
  exact le_of_not_gt fun h => he ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩

private def frame (a : Site) (U : Field Site G) : ℕ → Site → G
  | 0, _ => 1
  | n+1, x =>
    if h : (raised a x).Nonempty then
      let i := (raised a x).max' h
      frame a U n (x - basis i) * U (x - basis i,i)
    else 1

def axial (a : Site) (U : Field Site G) (x : Site) := frame a U (height a x) x

theorem axial_step (U : Field Site G) (hx : a ≤ x) (hi : ∀ j, i < j → x j = a j) :
    axial a U (x + basis i) = axial a U x * U (x,i) := by
  have hm : i ∈ raised a (x + basis i) := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [add_at,ite_eq_left rfl]; have hh : a i ≤ x i := hx i; omega
  have hn : (raised a (x + basis i)).Nonempty := ⟨i,hm⟩
  have he : (raised a (x + basis i)).max' hn = i := by
    refine le_antisymm ?_ (le_max' _ _ hm)
    let j := (raised a (x + basis i)).max' hn
    by_contra! hj
    have hj' : i < j := hj
    have hg : a j < (x + basis i) j := (mem_filter.mp (max'_mem _ hn)).2
    rw [add_at,ite_eq_right hj'.ne',hi j hj',add_zero] at hg
    exact (lt_irrefl _ hg)
  rw [axial,next a hx,frame,dite_eq_left hn]
  simp [he,axial]

private theorem axial_error (hd : Invariant d) (hc : Control d U (Set.Icc a b) δ) (hn : 0 ≤ δ)
    (hx : a ≤ x) (hi : x + basis i ≤ b) :
    d (axial a U x * U (x,i)) (axial a U (x + basis i)) ≤ height a x * δ := by
  induction hnx : height a x using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases h : ∀ j, i < j → x j = a j
    · rw [axial_step U hx h,hd.self]; positivity
    have hh : (raised a x).Nonempty := by
      by_contra ht
      exact h (fun j _ => congrFun (lower hx ht) j)
    obtain ⟨y,j,hy,rfl,hj⟩ := last_step hh hx
    have hij : i < j := by
      by_contra! hji
      apply h
      intro k hk
      have h' := lt_of_le_of_lt hji hk
      rw [add_at,ite_eq_right h'.ne',add_zero,hj k h']
    have hy' : a ≤ y + basis i := hy.trans (le_step _ _)
    have hji : y + basis j + basis i = y + basis i + basis j := add_right_comm ..
    have hib := (le_step (y + basis i) j).trans (hji ▸ hi : y + basis i + basis j ≤ b)
    have he := hc y j i ⟨hy,(le_step _ _).trans hib⟩ ⟨hx,(le_step _ _).trans hi⟩
      ⟨hy',hib⟩ ⟨hx.trans (le_step _ _), hi⟩
    rw [next a hy] at hnx
    have hprev := ih (height a y) (by omega) hy hib rfl
    rw [hji,axial_step U hy hj,axial_step U hy' (i := j) (fun k hk => by
      rw [add_at,ite_eq_right (hij.trans hk).ne',add_zero,hj k hk]), ← hnx, Nat.cast_add,Nat.cast_one]
    rw [add_mul,one_mul,add_comm _ δ]
    refine (hd.triangle _ (axial a U y * U (y,i) * U (y + basis i,j)) _).trans
      (add_le_add ?_ ?_)
    · rwa [mul_assoc,mul_assoc,hd.left]
    · rwa [hd.right]

/-- Every side of the rectangle has at most 2N edges. -/
def Width (N : ℕ) (a b : Site) : Prop := ∀ i, b i - a i ≤ 2 * (N:ℤ)

variable {N : ℕ}

theorem short_height (hw : Width N a b) (hx : x ≤ b) :
    (height a x : ℝ) ≤ 8 * (N : ℝ) := by
  have hh : ∑ i, (x i - a i) ≤ 8 * (N : ℤ) := by
    refine le_trans (sum_le_sum (g := fun _ => 2 * (N:ℤ)) fun i _ =>
      (by have hu : x i ≤ b i := hx i; have hl := hw i; omega : x i - a i ≤ 2*(N:ℤ))) ?_
    simp [Axis]; omega
  exact_mod_cast (show height a x ≤ 8 * N by unfold height; omega)

theorem rectangle (hd : Invariant d) (hc : Control d U (Set.Icc a b) δ)
    (hn : 0 ≤ δ) (hw : Width N a b) :
    Aligned d U (Set.Icc a b) (axial a U) (8*N*δ) :=
  fun _ _ hx hi => (axial_error hd hc hn hx.1 hi.2).trans
    (mul_le_mul_of_nonneg_right (short_height hw hx.2) hn)

variable {g h : Site → G}

theorem Invariant.change (hd : Invariant d) (p q r s : G) :
    |d p q - d r s| ≤ d p r + d q s := by
  rw [abs_le]
  have h₁ := hd.triangle p r q
  have h₂ := hd.triangle r s q
  have h₃ := hd.triangle r p s
  have h₄ := hd.triangle p q s
  rw [hd.symm s q] at h₂
  rw [hd.symm r p] at h₃
  constructor <;> linarith

theorem Aligned.mono (h : Aligned d U X g ε) (hsub : Y ⊆ X) : Aligned d U Y g ε :=
  fun x i hx hi => h x i (hsub hx) (hsub hi)

theorem Aligned.rebase (hg : Aligned d U X g ε) (hd : Invariant d) (p : Site) (v : G) :
    ∃ h, Aligned d U X h ε ∧ h p = v := by
  refine ⟨fun x => v * (g p)⁻¹ * g x, ?_, by simp [mul_assoc]⟩
  intro x i hx hi
  rw [mul_assoc (v * (g p)⁻¹),hd.left]
  exact hg x i hx hi

private theorem from_base (hd : Invariant d) (hg : Aligned d U (Set.Icc a b) g ε)
    (hh : Aligned d U (Set.Icc a b) h ε) (hx : x ∈ Set.Icc a b) :
    |d (g a) (h a) - d (g x) (h x)| ≤ height a x * (2*ε) := by
  induction hnx : height a x using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hr : (raised a x).Nonempty
    · obtain ⟨y,i,hy,rfl,_⟩ := last_step hr hx.1
      rw [next a hy] at hnx
      have hy' : y ∈ Set.Icc a b := ⟨hy,(le_step _ _).trans hx.2⟩
      have hprev := ih (height a y) (by omega) hy' rfl
      have hs := (hd.change _ _ _ _).trans
        (add_le_add (hg y i hy' hx) (hh y i hy' hx))
      rw [hd.right,← two_mul] at hs
      rw [← hnx, Nat.cast_add, Nat.cast_one,add_mul,one_mul]
      exact (abs_sub_le _ (d (g y) (h y)) _).trans (add_le_add hprev hs)
    · obtain rfl := lower hx.1 hr
      simp [height] at hnx
      simp [← hnx]

theorem overlap (hd : Invariant d) (hn : 0 ≤ ε)
    (hg : Aligned d U (Set.Icc a b) g ε)
    {a' b' : Site} (hh : Aligned d U (Set.Icc a' b') h ε)
    (hw : Width N a b)
    (hy : y ∈ Set.Icc a b ∩ Set.Icc a' b')
    (hx : x ∈ Set.Icc a b ∩ Set.Icc a' b') :
    d (g x) (h x) ≤ d (g y) (h y) + 32*N*ε := by
  have hw' : Width N (a ⊔ a') (b ⊓ b') := by
    intro i
    exact (sub_le_sub (show (b ⊓ b') i ≤ b i from inf_le_left)
      (show a i ≤ (a ⊔ a') i from le_sup_left)).trans (hw i)
  have he (z : Site) (hz : z ∈ Set.Icc a b ∩ Set.Icc a' b') :
      |d (g (a ⊔ a')) (h (a ⊔ a')) - d (g z) (h z)| ≤ 8*N*(2*ε) := by
    refine (from_base (x := z) (b := b ⊓ b') hd (hg.mono ?_) (hh.mono ?_) ?_).trans
      (mul_le_mul_of_nonneg_right (short_height hw' ?_) (by positivity))
    all_goals simp only [Set.mem_Icc,Set.mem_inter_iff] at hz
    all_goals first
      | exact fun w h => ⟨le_sup_left.trans h.1,h.2.trans inf_le_left⟩
      | exact fun w h => ⟨le_sup_right.trans h.1,h.2.trans inf_le_right⟩
      | exact ⟨sup_le hz.1.1 hz.2.1, le_inf hz.1.2 hz.2.2⟩
      | exact le_inf hz.1.2 hz.2.2
  linarith [(abs_le.mp (he _ hx)).1,(abs_le.mp (he _ hy)).2]

/-- Assemble a site gauge from frames on an edge cover. -/
theorem glue {J : Type*} (hd : Invariant d) {A : J → Set Site} {p : J → Site → G}
    (cover : ∀ x i, x ∈ X → x + basis i ∈ X → ∃ j, x ∈ A j ∧ x + basis i ∈ A j)
    (hp : ∀ j, Aligned d U (A j) (p j) ε) {L : ℝ}
    (matchAt : ∀ j k x, x ∈ A j → x ∈ A k → d (p j x) (p k x) ≤ L) :
    ∃ g, Aligned d U X g (ε + 2 * L) := by
  let g (x : Site) := if h : ∃ j, x ∈ A j then p h.choose x else 1
  have he (j : J) (x : Site) (hx : x ∈ A j) : d (g x) (p j x) ≤ L := by
    have hh : ∃ k, x ∈ A k := ⟨j,hx⟩
    rw [show g x = p hh.choose x by simp [g,hh]]
    exact matchAt _ _ _ hh.choose_spec hx
  refine ⟨g, ?_⟩
  intro x i hx hy
  obtain ⟨j,hj,hj'⟩ := cover x i hx hy
  have ht := (abs_le.mp (hd.change (g x * U (x,i)) (g (x+basis i))
    (p j x * U (x,i)) (p j (x+basis i)))).2
  rw [hd.right] at ht
  linarith [hp j x i hj hj',he j _ hj,he j _ hj']

variable {R : ℕ}

def outside (a b : Site) (R : ℕ) :=
  {x ∈ Set.Icc a b | ∃ i, (R:ℤ) < x i ∨ x i < -(R:ℤ)}

private def upper (a b : Site) (R : ℕ) (i : Axis) :=
  Set.Icc (Function.update a i ((R:ℤ)+1)) b
private def lowerSlab (a b : Site) (R : ℕ) (i : Axis) :=
  Set.Icc a (Function.update b i (-(R:ℤ)-1))

structure Surrounds (a b : Site) (R : ℕ) : Prop where
  low : ∀ i, a i < -(R:ℤ)
  high : ∀ i, (R:ℤ) < b i

theorem Surrounds.ordered (hr : Surrounds a b R) : a ≤ b := by
  intro i
  have := hr.low i
  have := hr.high i
  change a i ≤ b i
  omega

private theorem mem_upper (hr : Surrounds a b R) :
    x ∈ upper a b R i ↔ x ∈ Set.Icc a b ∧ (R:ℤ) < x i := by
  constructor
  · intro h
    have ht : Function.update a i ((R:ℤ)+1) i ≤ x i := h.1 i
    rw [Function.update_self] at ht
    refine ⟨⟨?_,h.2⟩,by omega⟩
    intro j
    by_cases hj : j = i
    · subst j
      exact (hr.low _).le.trans ((show -(R:ℤ) ≤ R + 1 by omega).trans ht)
    · simpa [hj] using h.1 j
  · rintro ⟨⟨hx,hy⟩,ht⟩
    refine ⟨?_,hy⟩
    intro j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self]; omega
    · simpa [hj] using hx j

private theorem mem_lower (hr : Surrounds a b R) :
    x ∈ lowerSlab a b R i ↔ x ∈ Set.Icc a b ∧ x i < -(R:ℤ) := by
  constructor
  · intro h
    have ht : x i ≤ Function.update b i (-(R:ℤ)-1) i := h.2 i
    rw [Function.update_self] at ht
    refine ⟨⟨h.1,?_⟩,by omega⟩
    intro j
    by_cases hj : j = i
    · subst j
      exact ht.trans ((show -(R:ℤ)-1 ≤ R by omega).trans (hr.high _).le)
    · simpa [hj] using h.2 j
  · rintro ⟨⟨hx,hy⟩,ht⟩
    refine ⟨hx,?_⟩
    intro j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self]; omega
    · simpa [hj] using hy j

private theorem slab_cover (hr : Surrounds a b R)
    (hx : x ∈ outside a b R) (hy : x + basis i ∈ outside a b R) :
    (∃ j, x ∈ upper a b R j ∧ x + basis i ∈ upper a b R j) ∨
    (∃ j, x ∈ lowerSlab a b R j ∧ x + basis i ∈ lowerSlab a b R j) := by
  obtain ⟨j,hj⟩ := hx.2
  rcases hj with hj|hj
  · exact Or.inl ⟨j,(mem_upper hr).mpr ⟨hx.1,hj⟩,
      (mem_upper hr).mpr ⟨hy.1,hj.trans_le (le_step x i j)⟩⟩
  obtain ⟨k,hk⟩ := hy.2
  rcases hk with hk|hk
  · by_cases h : j = i
    · subst j
      by_cases hki : k = i
      · subst k
        rw [add_at,ite_eq_left rfl] at hk; omega
      rw [add_at,ite_eq_right hki,add_zero] at hk
      exact Or.inl ⟨k,(mem_upper hr).mpr ⟨hx.1,hk⟩,
        (mem_upper hr).mpr ⟨hy.1,hk.trans_le (le_step x i k)⟩⟩
    exact Or.inr ⟨j,(mem_lower hr).mpr ⟨hx.1,hj⟩,(mem_lower hr).mpr
      ⟨hy.1,by rwa [add_at,ite_eq_right h,add_zero]⟩⟩
  · exact Or.inr ⟨k,(mem_lower hr).mpr ⟨hx.1,lt_of_le_of_lt (le_step x i k) hk⟩,
      (mem_lower hr).mpr ⟨hy.1,hk⟩⟩

private theorem upper_width (hr : Surrounds a b R) (hw : Width N a b) (i : Axis) :
    Width N (Function.update a i ((R:ℤ)+1)) b := by
  intro j
  by_cases hj : j = i
  · subst j
    rw [Function.update_self]
    have := hw i
    have := hr.low i
    omega
  · simpa [hj] using hw j

private theorem lower_width (hr : Surrounds a b R) (hw : Width N a b) (i : Axis) :
    Width N a (Function.update b i (-(R:ℤ)-1)) := by
  intro j
  by_cases hj : j = i
  · subst j
    rw [Function.update_self]
    have := hw i
    have := hr.high i
    omega
  · simpa [hj] using hw j

private def corner (a b : Site) (S : Finset Axis) : Site := fun i =>
  if i ∈ S then a i else b i

private theorem corner_in (hr : Surrounds a b R) (S : Finset Axis) :
    corner a b S ∈ Set.Icc a b := by
  constructor
  · intro j
    unfold corner
    split
    · exact le_rfl
    · exact hr.ordered j
  · intro j
    unfold corner
    split
    · exact hr.ordered j
    · exact le_rfl

private theorem corner_low (hr : Surrounds a b R) {S : Finset Axis} (hi : i ∈ S) :
    corner a b S ∈ lowerSlab a b R i :=
  (mem_lower hr).mpr ⟨corner_in hr S, by simpa [corner,hi] using hr.low i⟩

private theorem corner_high (hr : Surrounds a b R) {S : Finset Axis} (hi : i ∉ S) :
    corner a b S ∈ upper a b R i :=
  (mem_upper hr).mpr ⟨corner_in hr S, by simpa [corner,hi] using hr.high i⟩

private theorem third (i j : Axis) : ∃ k : Axis, k ≠ i ∧ k ≠ j := by
  fin_cases i <;> fin_cases j <;> decide

/-- The factor consists of one axial cost and two changes of frame.
Each change costs at most five overlap comparisons. -/
def shellCost (N : ℕ) : ℝ := 8*N + 2560*(N:ℝ)^2

theorem shell (hd : Invariant d) (hn : 0 ≤ δ)
    (hr : Surrounds a b R) (hw : Width N a b) (hc : Control d U (outside a b R) δ) :
    ∃ g, Aligned d U (outside a b R) g (shellCost N * δ) := by
  let e : ℝ := 8*N*δ
  let c : ℝ := 32*N*e
  have he : 0 ≤ e := by unfold e; positivity
  have hh : 0 ≤ c := by unfold c; positivity
  have hu (i : Axis) : ∃ g, Aligned d U (upper a b R i) g e ∧ g b = 1 := by
    refine (rectangle hd (hc.mono ?_) hn (upper_width hr hw i)).rebase hd b 1
    intro x hx
    obtain ⟨h,h'⟩ := (mem_upper hr).mp hx
    exact ⟨h,i,Or.inl h'⟩
  choose p hp hpb using hu
  have hup (i j : Axis) (x : Site) (hi : x ∈ upper a b R i)
      (hj : x ∈ upper a b R j) : d (p i x) (p j x) ≤ c := by
    have hb (k : Axis) : b ∈ upper a b R k :=
      (mem_upper hr).mpr ⟨⟨hr.ordered,le_rfl⟩,hr.high k⟩
    have h := overlap hd he (hp i) (hp j) (upper_width hr hw i) ⟨hb i,hb j⟩ ⟨hi,hj⟩
    simpa only [hpb,hd.self,zero_add] using h
  choose k hk using (fun i => third i i)
  have hl (j : Axis) : ∃ g, Aligned d U (lowerSlab a b R j) g e ∧
      g (corner a b {j}) = p (k j) (corner a b {j}) := by
    refine (rectangle hd (hc.mono ?_) hn (lower_width hr hw j)).rebase hd _ _
    intro x hx
    obtain ⟨h,h'⟩ := (mem_lower hr).mp hx
    exact ⟨h,j,Or.inr h'⟩
  choose q hq hqc using hl
  have cross (i j : Axis) (x : Site) (hi : x ∈ upper a b R i)
      (hj : x ∈ lowerSlab a b R j) : d (p i x) (q j x) ≤ 2*c := by
    have hij : i ≠ j := by
      intro h; subst j
      have := ((mem_upper hr).mp hi).2
      have := ((mem_lower hr).mp hj).2
      omega
    have hu := corner_high (i := i) (S := {j}) hr (by simpa using hij)
    have hv := corner_low (i := j) (S := {j}) hr (by simp)
    have hw' := corner_high (i := k j) (S := {j}) hr (by simpa using (hk j).1)
    have h := overlap hd he (hp i) (hq j) (upper_width hr hw i) ⟨hu,hv⟩ ⟨hi,hj⟩
    rw [hqc] at h
    exact h.trans ((add_le_add (hup _ _ _ hu hw') le_rfl).trans_eq (two_mul _).symm)
  have hdown (i j : Axis) (x : Site) (hi : x ∈ lowerSlab a b R i)
      (hj : x ∈ lowerSlab a b R j) : d (q i x) (q j x) ≤ 5*c := by
    obtain ⟨l,hli,hlj⟩ := third i j
    have hu := corner_high (i := l) (S := {i,j}) hr (by simp [hli,hlj])
    have hv := corner_low (i := i) (S := {i,j}) hr (by simp)
    have hw' := corner_low (i := j) (S := {i,j}) hr (by simp)
    have h := overlap hd he (hq i) (hq j) (lower_width hr hw i) ⟨hv,hw'⟩ ⟨hi,hj⟩
    have ht := hd.triangle (q i (corner a b {i,j})) (p l (corner a b {i,j}))
      (q j (corner a b {i,j}))
    rw [hd.symm (q i _) (p l _)] at ht
    change d _ _ ≤ d _ _ + c at h
    linarith [cross _ _ _ hu hv,cross _ _ _ hu hw']
  let A : Axis ⊕ Axis → Set Site := Sum.elim (upper a b R) (lowerSlab a b R)
  let f : Axis ⊕ Axis → Site → G := Sum.elim p q
  have hc' : shellCost N * δ = e + 2 * (5*c) := by unfold shellCost c e; ring
  rw [hc']
  refine glue (A := A) (p := f) hd ?_ ?_ ?_
  · intro x i hx hy
    rcases slab_cover hr hx hy with ⟨j,h⟩ | ⟨j,h⟩
    · exact ⟨Sum.inl j,h⟩
    · exact ⟨Sum.inr j,h⟩
  · rintro (i|i)
    · exact hp i
    · exact hq i
  · rintro (i|i) (j|j) x hi hj
    · exact (hup _ _ _ hi hj).trans (by linarith)
    · exact (cross _ _ _ hi hj).trans (by linarith)
    · rw [hd.symm]
      exact (cross _ _ _ hj hi).trans (by linarith)
    · exact hdown _ _ _ hi hj

theorem Aligned.gauged (h : Aligned d U X g ε) (hd : Invariant d)
    (hx : x ∈ X) (hi : x + basis i ∈ X) :
    d (gauge basis g U (x,i)) 1 ≤ ε := by
  have hh := hd.right (g x * U (x,i)) (g (x+basis i)) (g (x+basis i))⁻¹
  rw [mul_inv_cancel] at hh
  exact hh.trans_le (h x i hx hi)

open CenteredTileBound
open SU2WilsonBlockPilot (SU2)

theorem chord : Invariant gap :=
  ⟨fun x => by simp [gap], symm, triangle, left, right⟩

theorem su2 {V : Field Site SU2} (hn : 0 ≤ δ)
    (hr : Surrounds a b R) (hw : Width N a b)
    (hc : ∀ x i j, x ∈ outside a b R → x + basis i ∈ outside a b R →
      x + basis j ∈ outside a b R → x + basis i + basis j ∈ outside a b R →
      curve basis V x (i,false) (j,false) ≤ δ) :
    ∃ g, ∀ x i, x ∈ outside a b R → x + basis i ∈ outside a b R →
      gap (gauge basis g V (x,i)) 1 ≤ shellCost N * δ := by
  have h : Control gap V (outside a b R) δ := by
    intro x i j hx hi hj hij
    have ht := hc x i j hx hi hj hij
    rw [← unit_rect] at ht
    simpa [rect,run,lengthVec,CenteredWords.read,delta] using ht
  obtain ⟨g,hg⟩ := shell chord hn hr hw h
  exact ⟨g, fun _ _ => hg.gauged chord⟩

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge
