import Mettapedia.QuantumTheory.YangMills.PuncturedGauge

/-!
# A fixed tree and an extension through a cubical hole

All paths to the upper corner have at most 8N edges. They depend on
the box and hole alone. In tree coordinates fill the remaining edges
with identity. Returning to the original exterior frames gives a
continuous map on compact link fields and a linear map on additive
potentials. The new curvature is bounded by the exterior curvature.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge

open CenteredConnectors CenteredWords

variable {a b x : Site} {i : Axis} {N R : ℕ}

private theorem neighbor (hi : x i < b i) (hx : x ≤ b) : x + basis i ≤ b := by
  intro j
  change (x + basis i) j ≤ b j
  rw [add_at]; split
  · subst j; omega
  · rw [add_zero]; exact hx j

theorem upward (hr : Surrounds a b R) (hx : x ∈ outside a b R) (h : x ≠ b) :
    ∃ i, x + basis i ∈ outside a b R := by
  have hn : ∃ i, x i < b i := by
    by_contra! hh
    exact h (le_antisymm hx.1.2 hh)
  obtain ⟨i,hi⟩ := hn
  have hstep (j : Axis) (hj : x j < b j) :
      x + basis j ∈ Set.Icc a b :=
    ⟨hx.1.1.trans (le_step x j),neighbor hj hx.1.2⟩
  by_cases hu : ∃ j, (R:ℤ) < x j
  · obtain ⟨j,hj⟩ := hu
    exact ⟨i,hstep i hi,j,Or.inl (hj.trans_le (le_step x i j))⟩
  obtain ⟨k,hk⟩ := hx.2
  have hk' := hk.resolve_left fun hh => hu ⟨k,hh⟩
  obtain ⟨j,hj⟩ : ∃ j : Axis, j ≠ k := exists_ne k
  have hj' := (le_of_not_gt fun hg => hu ⟨j,hg⟩).trans_lt (hr.high j)
  exact ⟨j,hstep j hj',k,Or.inr (by rwa [add_at,ite_eq_right hj.symm,add_zero])⟩

variable {G : Type*} [Group G] {U : Field Site G} {X : Set Site}

private def ascend (X : Set Site) (U : Field Site G) : ℕ → Site → G
  | 0, _ => 1
  | n+1, x =>
    if h : ∃ i, x + basis i ∈ X then
      let i := h.choose
      ascend X U n (x + basis i) * (U (x,i))⁻¹
    else 1

/-- Gauge fixing by a forest with one root at b. -/
def tree (X : Set Site) (b : Site) (U : Field Site G) (x : Site) :=
  ascend X U (height x b) x

theorem tree_root (X : Set Site) (b : Site) (U : Field Site G) :
    tree X b U b = 1 := by simp [tree,height,ascend]

theorem tree_parent (hr : Surrounds a b R) (hx : x ∈ outside a b R) (h : x ≠ b) :
    ∃ i, x + basis i ∈ outside a b R ∧
      ∀ {H : Type*} [Group H] (V : Field Site H),
        tree (outside a b R) b V x * V (x,i) = tree (outside a b R) b V (x + basis i) := by
  have hp := upward hr hx h
  refine ⟨hp.choose, hp.choose_spec, ?_⟩
  intro H _ V
  rw [tree,previous hp.choose hp.choose_spec.1.2,ascend,dite_eq_left hp]
  simp [tree]

variable {d : G → G → ℝ} {g : Site → G} {δ ε : ℝ}

theorem tree_compare (hd : Invariant d) (hr : Surrounds a b R)
    (hg : Aligned d U (outside a b R) g ε) (hb : g b = 1)
    (hx : x ∈ outside a b R) :
    d (tree (outside a b R) b U x) (g x) ≤ height x b * ε := by
  induction hnx : height x b using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases h : x = b
    · subst x
      simp [height] at hnx
      simp [← hnx,hb,tree_root,hd.self]
    obtain ⟨i,hi,hstep⟩ := tree_parent hr hx h
    rw [previous i hi.1.2] at hnx
    have hu := ih (height (x+basis i) b) (by omega) hi rfl
    rw [← hnx,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← hd.right _ _ (U (x,i)),hstep U]
    refine (hd.triangle _ (g (x+basis i)) _).trans (add_le_add hu ?_)
    rw [hd.symm]
    exact hg x i hx hi

def treeCost (N : ℕ) := (1+16*(N:ℝ)) * shellCost N

theorem tree_align (hd : Invariant d) (hn : 0 ≤ δ)
    (hr : Surrounds a b R) (hw : Width N a b) (hc : Control d U (outside a b R) δ) :
    Aligned d U (outside a b R) (tree (outside a b R) b U) (treeCost N * δ) := by
  obtain ⟨g,hg⟩ := shell hd hn hr hw hc
  obtain ⟨f,hf,hb⟩ := hg.rebase hd b 1
  have hh (y : Site) (hy : y ∈ outside a b R) :
      d (tree (outside a b R) b U y) (f y) ≤ 8*N*(shellCost N * δ) := by
    have hw' : Width N y b := by
      intro i
      exact (sub_le_sub_left (hy.1.1 i) (b i)).trans (hw i)
    exact (tree_compare hd hr hf hb hy).trans
      (mul_le_mul_of_nonneg_right (short_height hw' le_rfl) (by unfold shellCost; positivity))
  intro x i hx hi
  have hv := (abs_le.mp (hd.change (tree (outside a b R) b U x * U (x,i))
    (tree (outside a b R) b U (x+basis i)) (f x * U (x,i)) (f (x+basis i)))).2
  rw [hd.right] at hv
  unfold treeCost
  linarith [hf x i hx hi, hh _ hx, hh _ hi]

def sectionAt (X : Set Site) (b : Site) (U : Field Site G) (x : Site) :=
  if x ∈ X then tree X b U x else 1

/-- Preserve exactly the exterior links. All other links are pure
gauge in the frame computed from the exterior. -/
def fill (X : Set Site) (b : Site) (U : Field Site G) : Field Site G :=
  fun l => if l.1 ∈ X ∧ l.1 + basis l.2 ∈ X then U l
    else (sectionAt X b U l.1)⁻¹ * sectionAt X b U (l.1 + basis l.2)

theorem fill_eq (b : Site) (U : Field Site G) (hx : x ∈ X) (hi : x+basis i ∈ X) :
    fill X b U (x,i) = U (x,i) := by simp [fill,hx,hi]

theorem fill_congr (b : Site) {V : Field Site G}
    (h : ∀ x i, x ∈ X → x+basis i ∈ X → U (x,i) = V (x,i)) :
    fill X b U = fill X b V := by
  have he (n : ℕ) (x : Site) (hx : x ∈ X) : ascend X U n x = ascend X V n x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [ascend,ascend]
      by_cases hp : ∃ i, x + basis i ∈ X
      · simp only [dite_eq_left hp,ih _ hp.choose_spec,h x _ hx hp.choose_spec]
      · simp [hp]
  have hg : sectionAt X b U = sectionAt X b V := by
    funext y
    by_cases hy : y ∈ X
    · simp [sectionAt,tree,hy,he _ _ hy]
    · simp [sectionAt,hy]
  funext ⟨y,j⟩
  simp only [fill,hg]
  split
  · next hi => exact h y j hi.1 hi.2
  · rfl

theorem Aligned.full (hg : Aligned d U X (tree X b U) ε) (hd : Invariant d) (hn : 0 ≤ ε) :
    Aligned d (fill X b U) Set.univ (sectionAt X b U) ε := by
  intro x i _ _
  by_cases hx : x ∈ X ∧ x+basis i ∈ X
  · simpa [sectionAt,fill,hx.1,hx.2] using hg x i hx.1 hx.2
  · simpa [fill,hx,hd.self] using hn

theorem Aligned.squares (hg : Aligned d U X g ε) (hd : Invariant d) :
    Control d U X (4*ε) := by
  have pair (x : Site) (i j : Axis) (hx : x ∈ X) (hi : x + basis i ∈ X)
      (hij : x + basis i + basis j ∈ X) :
      d (g x * (U (x,i) * U (x + basis i,j))) (g (x+basis i+basis j)) ≤ ε+ε := by
    rw [← mul_assoc]
    refine (hd.triangle _ (g (x+basis i) * U (x+basis i,j)) _).trans
      (add_le_add ?_ (hg _ _ hi hij))
    rw [hd.right]
    exact hg _ _ hx hi
  intro x i j hx hi hj hij
  have he : x + basis j + basis i = x + basis i + basis j := add_right_comm ..
  have h := pair x j i hx hj (by rwa [he])
  rw [he] at h
  rw [← hd.left (g x)]
  refine (hd.triangle _ (g (x+basis i+basis j)) _).trans ?_
  rw [hd.symm (g (x+basis i+basis j))]
  exact (add_le_add (pair x i j hx hi hij) h).trans_eq (by ring)

theorem fill_control (hd : Invariant d) (hn : 0 ≤ δ)
    (hr : Surrounds a b R) (hw : Width N a b) (hc : Control d U (outside a b R) δ) :
    Control d (fill (outside a b R) b U) Set.univ (4 * (treeCost N * δ)) :=
  ((tree_align hd hn hr hw hc).full hd
    (by unfold treeCost shellCost; positivity)).squares hd

section Continuity

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem tree_continuous (X : Set Site) (b : Site) :
    Continuous (tree X b (G := G)) := by
  have he (n : ℕ) (x : Site) : Continuous (fun U : Field Site G => ascend X U n x) := by
    induction n generalizing x with
    | zero => exact continuous_const
    | succ n ih =>
      by_cases hp : ∃ i, x + basis i ∈ X
      · simp only [ascend,dite_eq_left hp]
        exact (ih _).mul (continuous_apply _).inv
      · simp [ascend,hp]; exact continuous_const
  exact continuous_pi fun x => he _ x

theorem fill_continuous (X : Set Site) (b : Site) :
    Continuous (fill X b (G := G)) := by
  have he (x : Site) : Continuous (fun U : Field Site G => sectionAt X b U x) := by
    by_cases hx : x ∈ X
    · simp [sectionAt,hx]
      have h := (continuous_apply x).comp (tree_continuous (G := G) X b)
      exact h
    · simp [sectionAt,hx]; exact continuous_const
  apply continuous_pi
  rintro ⟨x,i⟩
  by_cases hx : x ∈ X ∧ x+basis i ∈ X
  · simp [fill,hx]
    exact continuous_apply _
  · simp [fill,hx]
    exact (he x).inv.mul (he (x+basis i))

end Continuity

/-- Pairing two fields by a homomorphism commutes with the extension. -/
theorem fill_pair (X : Set Site) (b : Site) (U V : Field Site G) (f : G × G →* G)
    (l : Site × Axis) :
    fill X b (fun e => f (U e,V e)) l = f (fill X b U l,fill X b V l) := by
  let W := fun e => f (U e,V e)
  have he (n : ℕ) (x : Site) : ascend X W n x = f (ascend X U n x,ascend X V n x) := by
    induction n generalizing x with
    | zero => exact f.map_one.symm
    | succ n ih =>
      by_cases hp : ∃ i, x + basis i ∈ X
      · simp only [ascend,dite_eq_left hp,ih,W,← map_inv,← map_mul]
        rfl
      · simp only [ascend,dite_eq_right hp]
        exact f.map_one.symm
  have hh (x : Site) : sectionAt X b W x = f (sectionAt X b U x,sectionAt X b V x) := by
    by_cases h : x ∈ X
    · simp only [sectionAt,ite_eq_left h,tree,he]
    · simp only [sectionAt,ite_eq_right h]
      exact f.map_one.symm
  change fill X b W l = _
  unfold fill
  split
  · rfl
  · rw [hh,hh,← map_inv,← map_mul]
    rfl

section Linear

open Multiplicative

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private def combine (t : ℝ) : Multiplicative H × Multiplicative H →* Multiplicative H where
  toFun p := ofAdd (t • toAdd p.1 + toAdd p.2)
  map_one' := by simp
  map_mul' := by
    intro p q
    apply toAdd.injective
    simp [smul_add,add_add_add_comm]

private def extend (X : Set Site) (b : Site) (u : Field Site H) : Field Site H :=
  fun l => toAdd (fill X b (fun e => ofAdd (u e)) l)

private theorem extend_add (X : Set Site) (b : Site) (u v : Field Site H) (t : ℝ) :
    extend X b (t • u + v) = t • extend X b u + extend X b v := by
  funext l
  exact congrArg toAdd (fill_pair X b (fun e => ofAdd (u e)) (fun e => ofAdd (v e))
    (combine t) l)

/-- Linear extension of an additive potential. The value in the hole
is determined solely by the exterior. -/
def linear (X : Set Site) (b : Site) : Field Site H →ₗ[ℝ] Field Site H where
  toFun := extend X b
  map_add' u v := by simpa using extend_add X b u v 1
  map_smul' t u := by
    have hh := extend_add X b (0 : Field Site H) 0 1
    have hz : extend X b (0 : Field Site H) = 0 := by
      simpa using hh.symm
    simpa [hz] using extend_add X b u 0 t

theorem linear_eq (b : Site) (u : Field Site H) (hx : x ∈ X) (hi : x+basis i ∈ X) :
    linear X b u (x,i) = u (x,i) :=
  congrArg toAdd (fill_eq b (fun e => ofAdd (u e)) hx hi)

theorem linear_congr (b : Site) {u v : Field Site H}
    (h : ∀ x i, x ∈ X → x+basis i ∈ X → u (x,i) = v (x,i)) :
    linear X b u = linear X b v := by
  have he := fill_congr (X := X) b (U := fun e => ofAdd (u e)) (V := fun e => ofAdd (v e))
    (fun x i hx hi => congrArg ofAdd (h x i hx hi))
  exact congrArg (fun w : Field Site (Multiplicative H) => fun l => toAdd (w l)) he

def curl (u : Field Site H) (x : Site) (i j : Axis) :=
  u (x,i) + u (x+basis i,j) - (u (x,j) + u (x+basis j,i))

omit [NormedSpace ℝ H] in
private theorem additive :
    Invariant (fun p q : Multiplicative H => ‖toAdd p - toAdd q‖) where
  self := by simp
  symm _ _ := norm_sub_rev _ _
  triangle _ _ _ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  left := by simp
  right := by simp

theorem linear_control {u : Field Site H} (hn : 0 ≤ δ)
    (hr : Surrounds a b R) (hw : Width N a b)
    (hc : ∀ x i j, x ∈ outside a b R → x + basis i ∈ outside a b R →
      x + basis j ∈ outside a b R → x + basis i + basis j ∈ outside a b R →
      ‖curl u x i j‖ ≤ δ) (x : Site) (i j : Axis) :
    ‖curl (linear (outside a b R) b u) x i j‖ ≤ 4 * (treeCost N * δ) :=
  fill_control (U := fun e => ofAdd (u e)) additive hn hr hw hc x i j
    (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)

end Linear

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge
