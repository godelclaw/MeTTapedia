import Mettapedia.Algebra.TraceReplication
import Mettapedia.Analysis.PowerCoefficient
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.LinearCombination

/-!
# Visible spectral multiplicities on periodic transfer experiments

This is the algebraic implication from the spectral expansions. A
two-gap trace supplies three offsets. Every contribution at the square
of the second eigenvalue comes from a pair with a vacuum factor or
from the second eigenspace on both sides. A difference of the offsets
annihilates both vacuum terms. The single-gap expansion then recovers
the matrix products and the replicated scalar minors, even when the
larger spectral values are degenerate.
-/

set_option autoImplicit false
noncomputable section

open Filter Topology Matrix
open scoped Matrix.Norms.Elementwise

namespace Mettapedia.QuantumTheory.YangMills.TransferReplication

open Mettapedia.Analysis Mettapedia.Algebra.TraceReplication

variable {ι W : Type*} [Fintype ι] [DecidableEq ι]

abbrev Pair (ι : Type*) := Matrix ι ι ℝ × ℝ

/-- Subtract the action of the vacuum scalar on the candidate sector. -/
def residual (X : Pair ι) : Matrix ι ι ℝ := X.1 - X.2 • 1

/-- The measured covariance for each of the three gap offsets has the
indicated coefficient at the squared spectral value. Larger powers
may be present and can have either sign. -/
def OffsetTerms (r : ℝ) (P : W → Pair ι) (D : W → W → ℕ → ℕ → ℝ) :=
  ∀ A B, ∃ l u : ℝ, ∀ g : ℕ, g ≤ 2 →
    PowerCoefficient (D A B g) (r^2)
      (l + r^g * (residual (P A) * residual (P B)).trace + (r^2)^g * u)

/-- Three-offset comparison along periods tending to infinity. -/
def Faster (r : ℝ) (D : W → W → ℕ → ℕ → ℝ) :=
  ∀ A B g, g ≤ 2 → ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
    Tendsto (fun n ↦ ((r^2)^k n)⁻¹ * D A B g (k n)) atTop (𝓝 0)

/-- Centered trace pairing on the generating words. -/
theorem offset_pairing {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    {P : W → Pair ι} {D : W → W → ℕ → ℕ → ℝ}
    (ho : OffsetTerms r P D) (hf : Faster r D) (A B : W) :
    (residual (P A) * residual (P B)).trace = 0 := by
  obtain ⟨l,u,h⟩ := ho A B
  have he (g : ℕ) (hg : g ≤ 2) :
      l + r^g * (residual (P A) * residual (P B)).trace + (r^2)^g * u = 0 := by
    obtain ⟨k, hk, ha⟩ := hf A B g hg
    exact (h g hg).vanish hk ha
  have hx : r * (1-r)^2 * (residual (P A) * residual (P B)).trace = 0 := by
    linear_combination -(r^2) * he 0 (by decide) + (1+r^2) * he 1 (by decide) - he 2 (by decide)
  exact (mul_eq_zero.mp hx).resolve_left (by have := sub_pos.mpr hr'; positivity)

/-- Composition at a long intervening gap. The coefficient at one
retains the product on the candidate sector and the product on
the vacuum. -/
def Joined (P : W → Pair ι) (join : W → W → ℕ → W) :=
  ∀ A B, PowerCoefficient (fun n ↦ P (join A B n)) 1 (P A * P B)

variable {P : W → Pair ι} {join : W → W → ℕ → W}

omit [Fintype ι] [DecidableEq ι] in
private lemma extend (C : Pair ι → Prop) (h : ∀ A, C (P A)) (hz : C 0)
    (ha : ∀ x y, C x → C y → C (x+y)) (hs : ∀ (c : ℝ) x, C x → C (c • x))
    {x : Pair ι} (hx : x ∈ Submodule.span ℝ (Set.range P)) : C x := by
  refine Submodule.span_induction (p := fun y _ ↦ C y) ?_ hz
    (fun x y _ _ ↦ ha x y) (fun c y _ ↦ hs c y) hx
  rintro _ ⟨A, rfl⟩
  exact h A

private lemma Joined.mul_mem (h : Joined P join) (x y : Pair ι)
    (hx : x ∈ Submodule.span ℝ (Set.range P))
    (hy : y ∈ Submodule.span ℝ (Set.range P)) :
    x * y ∈ Submodule.span ℝ (Set.range P) := by
  let S := Submodule.span ℝ (Set.range P)
  refine extend (fun z ↦ z * y ∈ S) ?_ (by simp)
    (fun x y hx hy ↦ by rw [add_mul]; exact S.add_mem hx hy)
    (fun c z hz ↦ by rw [smul_mul_assoc]; exact S.smul_mem _ hz) hx
  intro A
  refine extend (fun z ↦ P A * z ∈ S) ?_ (by simp)
    (fun x y hx hy ↦ by rw [mul_add]; exact S.add_mem hx hy)
    (fun c z hz ↦ by rw [mul_smul_comm]; exact S.smul_mem _ hz) hy
  intro B
  exact (h A B).mem S (Eventually.of_forall fun n ↦
    Submodule.subset_span (Set.mem_range_self (join A B n)))

/-- The measured pairs span an algebra, with no invariant-subspace
closure assumption on the words. -/
def Joined.algebra (h : Joined P join) (h1 : 1 ∈ Set.range P) : Subalgebra ℝ (Pair ι) :=
  (Submodule.span ℝ (Set.range P)).toSubalgebra (Submodule.subset_span h1) h.mul_mem

omit [Fintype ι] in
private lemma residual_add (x y : Pair ι) : residual (x+y) = residual x + residual y := by
  simp only [residual, Prod.fst_add, Prod.snd_add, add_smul]
  abel

omit [Fintype ι] in
private lemma residual_smul (c : ℝ) (x : Pair ι) : residual (c • x) = c • residual x := by
  simp only [residual, Prod.smul_fst, Prod.smul_snd, smul_sub, smul_eq_mul, smul_smul]

private lemma pairing (h : ∀ A B, (residual (P A) * residual (P B)).trace = 0)
    {x y : Pair ι} (hx : x ∈ Submodule.span ℝ (Set.range P))
    (hy : y ∈ Submodule.span ℝ (Set.range P)) :
    (residual x * residual y).trace = 0 := by
  refine extend (fun z ↦ (residual z * residual y).trace = 0) ?_ (by simp [residual])
    (fun x y hx hy ↦ by rw [residual_add, add_mul, trace_add, hx, hy, add_zero])
    (fun c z hz ↦ by rw [residual_smul, smul_mul_assoc, trace_smul, hz, smul_zero]) hx
  intro A
  refine extend (fun z ↦ (residual (P A) * residual z).trace = 0) (h A) (by simp [residual])
    (fun x y hx hy ↦ by rw [residual_add, mul_add, trace_add, hx, hy, add_zero])
    (fun c z hz ↦ by rw [residual_smul, mul_smul_comm, trace_smul, hz, smul_zero]) hy

private abbrev first (C : Subalgebra ℝ (Pair ι)) : C →ₐ[ℝ] Matrix ι ι ℝ :=
  (AlgHom.fst ℝ _ _).comp C.val

private abbrev second (C : Subalgebra ℝ (Pair ι)) : C →ₐ[ℝ] ℝ :=
  (AlgHom.snd ℝ _ _).comp C.val

private lemma Joined.zero_trace (hj : Joined P join) (h1 : 1 ∈ Set.range P)
    (h : ∀ A B, (residual (P A) * residual (P B)).trace = 0)
    (x y : hj.algebra h1) (hx : second _ x = 0) (hy : second _ y = 0) :
    (first _ x * first _ y).trace = 0 := by
  have H := pairing h (x := x.val) (y := y.val) x.property y.property
  change x.val.2 = 0 at hx
  change y.val.2 = 0 at hy
  change (x.val.1 * y.val.1).trace = 0
  simpa only [residual, hx, hy, zero_smul, sub_zero] using H

variable {r : ℝ} {D : W → W → ℕ → ℕ → ℝ}

/-- The trace of every measured word must reproduce the vacuum scalar
with the full multiplicity of the second eigenspace. -/
theorem trace_identity (hr : 0 < r) (hr' : r < 1)
    (ho : OffsetTerms r P D) (hf : Faster r D)
    (hj : Joined P join) (h1 : 1 ∈ Set.range P) (A : W) :
    (P A).1.trace = Fintype.card ι * (P A).2 := by
  let C := hj.algebra h1
  exact trace_eq (first C) (second C) (hj.zero_trace h1 (offset_pairing hr hr' ho hf))
    (⟨P A, Submodule.subset_span (Set.mem_range_self A)⟩ : C)

/-- At any further scale u, let S be an invertible scalar minor of
the joined-word coefficient and M its simultaneous matrix coefficient.
When M factors through the product eigenspace, that space must support
at least one full copy of the second eigenspace per row of S. -/
theorem spectral_multiplicity (hr : 0 < r) (hr' : r < 1)
    (ho : OffsetTerms r P D) (hf : Faster r D)
    (hj : Joined P join) (h1 : 1 ∈ Set.range P)
    {κ δ : Type*} [Fintype κ] [DecidableEq κ] [Fintype δ]
    (A B : κ → W) (u : ℝ) (M : κ → κ → Matrix ι ι ℝ) (S : Matrix κ κ ℝ)
    (hu : ∀ i j, PowerCoefficient (fun n ↦ P (join (A i) (B j) n)) u (M i j, S i j))
    (hs : IsUnit S) (L : Matrix (κ × ι) δ ℝ) (R : Matrix δ (κ × ι) ℝ)
    (hLR : ∀ i j a b, M i j a b = (L*R) (i,a) (j,b)) :
    Fintype.card κ * Fintype.card ι ≤ Fintype.card δ := by
  let C := hj.algebra h1
  have hmem (i j : κ) : (M i j, S i j) ∈ C :=
    (hu i j).mem (Submodule.span ℝ (Set.range P)) (Eventually.of_forall fun n ↦
      Submodule.subset_span (Set.mem_range_self (join (A i) (B j) n)))
  let X : Matrix κ κ C := Matrix.of fun i j ↦ ⟨_, hmem i j⟩
  refine replication (first C) (second C) (hj.zero_trace h1 (offset_pairing hr hr' ho hf))
    X ?_ L R ?_
  · rwa [show (second C).toRingHom.mapMatrix X = S by ext i j; rfl]
  · ext ⟨i,a⟩ ⟨j,b⟩
    exact hLR i j a b

end Mettapedia.QuantumTheory.YangMills.TransferReplication
