import Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Rank of the linear curl on periodic boxes

For each real color the kernel consists of gradients and constant links.
A translate of a flat field differs from it by a gradient. Thus its
component perpendicular to all gradients and constants vanishes by a
sum of squares. This proof includes axes of period one.

Use all pairs as indices, padding the unused orientations with zero.
The coordinate norm then counts each unoriented face once.
-/

set_option autoImplicit false
noncomputable section
open Finset Module
open scoped RealInnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.MaxwellRank
open CenteredConnectors SU2CenteredBlock

abbrev Links (X : Type*) := EuclideanSpace ℝ (X × Axis)
abbrev Faces (X : Type*) := EuclideanSpace ℝ (X × Axis × Axis)

variable {X : Type*} [AddCommGroup X] (e : Axis → X)

/-- One constant in each link direction, together with a gradient. -/
def flat : ((X → ℝ) × (Axis → ℝ)) →ₗ[ℝ] Links X where
  toFun p := WithLp.toLp 2 fun l => p.1 (l.1 + e l.2) - p.1 l.1 + p.2 l.2
  map_add' _ _ := by ext; simp; ring
  map_smul' _ _ := by ext; simp; ring

def curl : Links X →ₗ[ℝ] Faces X where
  toFun A := WithLp.toLp 2 fun ⟨x,i,j⟩ => if i < j then
    A (x + e i,j) - A (x,j) - (A (x + e j,i) - A (x,i)) else 0
  map_add' A B := by ext ⟨x,i,j⟩; simp; split <;> ring
  map_smul' a A := by ext ⟨x,i,j⟩; simp; split <;> ring

lemma curl_flat (p) : curl e (flat e p) = 0 := by
  ext ⟨x,i,j⟩
  simp [curl, flat, add_right_comm x (e i) (e j)]
  intro; ring

lemma square {A : Links X} (h : curl e A = 0) (x : X) (i j : Axis) :
    A (x + e i,j) - A (x,j) = A (x + e j,i) - A (x,i) := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · simpa [curl, hij, sub_eq_zero] using congrArg (fun A : Faces X => A (x,i,j)) h
  · rfl
  · symm
    simpa [curl, hij, sub_eq_zero] using congrArg (fun A : Faces X => A (x,j,i)) h

variable [Fintype X]

lemma translate_sum (f : X → ℝ) (i : Axis) :
    ∑ x, f (x + e i) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight (e i)) f

lemma translate_sq {A : Links X} (ha : curl e A = 0) (i : Axis) :
    ‖flat e (fun x => A (x,i),0) + A‖ ^ 2 = ‖A‖ ^ 2 := by
  let f (x : X) := ∑ j : Axis, ‖A (x,j)‖ ^ 2
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  apply Eq.trans _ (translate_sum e f i)
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro j _
  have hx : (flat e (fun x => A (x,i),0) + A) (x,j) = A (x + e i,j) := by
    change A (x + e j,i) - A (x,i) + 0 + A (x,j) = _
    rw [← square e ha x i j]
    abel
  rw [hx]

/-- Every site is reached by taking positive steps along axes. -/
def Spans := ∀ x : X, ∃ n : Axis → ℕ, ∑ i, n i • e i = x

omit [Fintype X] in
lemma invariant (he : Spans e) {f : X → ℝ} (hf : ∀ x i, f (x + e i) = f x)
    (x : X) : f x = f 0 := by
  have hn (i : Axis) (k : ℕ) (y : X) : f (y + k • e i) = f y := by
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul, ← add_assoc, hf, ih]
  obtain ⟨n,rfl⟩ := he x
  suffices h : ∀ s : Finset Axis, f (∑ i ∈ s, n i • e i) = f 0 from h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, add_comm, hn, ih]

lemma flat_orthogonal (he : Spans e) {A : Links X} (hc : curl e A = 0)
    (ho : A ∈ (flat e).rangeᗮ) : A = 0 := by
  have hs (i : Axis) : flat e (fun x => A (x,i),0) = 0 := by
    let B := flat e (fun x => A (x,i),0)
    have h := (Submodule.mem_orthogonal _ _).mp ho B ⟨_,rfl⟩
    have hh := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero B A h
    rw [← sq, translate_sq e hc i] at hh
    exact norm_eq_zero.mp (by nlinarith [show 0 ≤ ‖B‖ from norm_nonneg B])
  have ha : flat e (0, fun i => A (0,i)) = A := by
    ext ⟨x,i⟩
    change (0 : ℝ) - 0 + A (0,i) = A (x,i)
    rw [sub_zero, zero_add]
    symm
    apply invariant e he (f := fun x => A (x,i))
    intro y j
    have h := congrArg (fun B : Links X => B (y,j)) (hs i)
    change A (y + e j,i) - A (y,i) + 0 = 0 at h
    exact sub_eq_zero.mp (by simpa using h)
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp ho A ⟨_,ha⟩)

theorem ker_curl (he : Spans e) : (curl e).ker = (flat e).range := by
  refine le_antisymm (fun A ha => ?_) ?_
  · let K := (flat e).range
    have hm := K.starProjection_apply_mem A
    have hk : curl e (A - K.starProjection A) = 0 := by
      obtain ⟨p,hp⟩ := hm
      rw [map_sub, ← hp, curl_flat, LinearMap.mem_ker.mp ha, sub_zero]
    have h := flat_orthogonal e he hk (Submodule.sub_starProjection_mem_orthogonal A)
    rw [sub_eq_zero.mp h]
    exact hm
  · rintro _ ⟨p,rfl⟩
    exact LinearMap.mem_ker.mpr (curl_flat e p)

lemma flat_zero (he : Spans e) {p : (X → ℝ) × (Axis → ℝ)} (hp : flat e p = 0) :
    p = (fun _ => p.1 0, 0) := by
  have hh (i : Axis) (x : X) : p.1 (x + e i) - p.1 x + p.2 i = 0 :=
    congrArg (fun A : Links X => A (x,i)) hp
  have hb (i : Axis) : p.2 i = 0 := by
    have h := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun x _ => hh i x)
    rw [sum_add_distrib, sum_sub_distrib, translate_sum, sub_self, zero_add,
      sum_const, card_univ, nsmul_eq_mul, sum_const_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by positivity)
  exact Prod.ext (funext (invariant e he (fun x i => by simpa [hb, sub_eq_zero] using hh i x)))
    (funext hb)

lemma gauge_dimension (he : Spans e) : finrank ℝ (flat e).ker = 1 := by
  let f : (flat e).ker →ₗ[ℝ] ℝ :=
    { toFun := fun p => p.1.1 0
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective f := by
    intro p q hh
    change p.1.1 0 = q.1.1 0 at hh
    apply Subtype.ext
    have h (u : (flat e).ker) := flat_zero e he (LinearMap.mem_ker.mp u.2)
    exact (h p).trans ((by rw [hh] : (fun _ => p.1.1 0, (0 : Axis → ℝ)) =
      (fun _ : X => q.1.1 0, 0)).trans (h q).symm)
  have hs : Function.Surjective f := by
    intro y
    have h : (fun _ : X => y, (0 : Axis → ℝ)) ∈ (flat e).ker := by
      apply LinearMap.mem_ker.mpr
      ext l
      simp [flat]
    exact ⟨⟨_,h⟩,rfl⟩
  rw [(LinearEquiv.ofBijective f ⟨hi,hs⟩).finrank_eq, finrank_self]

/-- Count the actual curvature variables, after removing gauge directions
and all four constant modes. -/
theorem curl_dimension (he : Spans e) :
    finrank ℝ (curl e).range = 3 * (Fintype.card X - 1) := by
  have h := (curl e).finrank_range_add_finrank_ker
  have k := (flat e).finrank_range_add_finrank_ker
  rw [ker_curl e he, finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin] at h
  rw [gauge_dimension e he, finrank_prod, finrank_pi, finrank_pi, Fintype.card_fin] at k
  omega

theorem box_spans (n : Axis → ℕ) [∀ i, NeZero (n i)] : Spans (unit n) := by
  intro x
  refine ⟨fun i => (x i).val, ?_⟩
  funext j
  rw [Finset.sum_apply, sum_eq_single j]
  · simp [unit, nsmul_eq_mul]
  · intro i _ hi
    simp [unit, hi.symm]
  · simp

theorem box_dimension (n : Axis → ℕ) [∀ i, NeZero (n i)] :
    finrank ℝ (curl (unit n)).range = 3 * ((∏ i, n i) - 1) := by
  rw [curl_dimension _ (box_spans n)]
  simp [Box, Fintype.card_pi, ZMod.card]

end Mettapedia.QuantumTheory.YangMills.MaxwellRank
