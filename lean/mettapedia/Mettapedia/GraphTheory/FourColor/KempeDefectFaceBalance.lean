import Mettapedia.GraphTheory.FourColor.KempeDefectCutLaw

/-! # Joint defect counting on pentagonal and hexagonal faces

On a properly edge-coloured facial cycle an edge is non-singular exactly
when its two facial neighbours have different colours. Pentagons have three
such edges; hexagons have zero, two, four or six. These are the small-face
instances of Fisk's facial parity lemma, as recalled by Ozeki (2019),
section 6.1.

Counting all colours together forces an edge surplus at odd faces. This
does not supply a successful Kempe switch or an L0 repair.
-/

namespace Mettapedia.GraphTheory.FourColor.KempeDefectFaceBalance

open scoped BigOperators

open KempeDefectCutLaw

theorem orientation_at (word : Fin 3 → Fin 3) (i : Fin 3) :
    cyclicOrientation (word i) (word (i + 1)) (word (i - 1)) =
      cyclicOrientation (word 0) (word 1) (word 2) := by
  revert word i
  decide +kernel

theorem rotated_distinct (word : Fin 3 → Fin 3) (proper : Function.Injective word)
    (i : Fin 3) :
    word i ≠ word (i + 1) ∧ word i ≠ word (i - 1) ∧
      word (i + 1) ≠ word (i - 1) := by
  revert word i
  decide +kernel

/-- The facial colours on both sides of one shared edge identify its actual
orientation defect. The cyclic positions are retained explicitly. -/
theorem shared_facial_defect (a b : Fin 3 → Fin 3)
    (properA : Function.Injective a) (properB : Function.Injective b)
    (i j : Fin 3) (shared : a i = b j) :
    (cyclicOrientation (a 0) (a 1) (a 2) ==
      cyclicOrientation (b 0) (b 1) (b 2)) =
      decide (a (i - 1) ≠ b (j + 1)) := by
  rw [← orientation_at a i, ← orientation_at b j, ← shared]
  have ha := rotated_distinct a properA i
  have hb := rotated_distinct b properB j
  rw [cyclicOrientation_shared_edge _ _ _ _ _ ha.1 ha.2.1 ha.2.2
    (shared ▸ hb.1) (shared ▸ hb.2.1) hb.2.2]
  simp
  generalize a (i - 1) = x
  generalize b (j + 1) = y
  fin_cases x <;> fin_cases y <;> rfl

def ProperCycle {n : ℕ} [NeZero n] (word : Fin n → Fin 3) : Prop :=
  ∀ i, word i ≠ word (i + 1)

def facialDefect {n : ℕ} [NeZero n] (word : Fin n → Fin 3) (i : Fin n) : Bool :=
  decide (word (i - 1) ≠ word (i + 1))

def cycleCount {n : ℕ} [NeZero n] (word : Fin n → Fin 3) : ℕ :=
  (Finset.univ.filter fun i => facialDefect word i).card

theorem pentagon_count (word : Fin 5 → Fin 3) (proper : ProperCycle word) :
    cycleCount word = 3 := by
  revert word
  unfold ProperCycle cycleCount facialDefect
  decide +kernel

theorem hexagon_count (word : Fin 6 → Fin 3) (proper : ProperCycle word) :
    cycleCount word = 0 ∨ cycleCount word = 2 ∨
      cycleCount word = 4 ∨ cycleCount word = 6 := by
  revert word
  unfold ProperCycle cycleCount facialDefect
  decide +kernel

/-- A positive hexagonal defect count is at least two. -/
theorem hexagon_positive (word : Fin 6 → Fin 3) (proper : ProperCycle word)
    (positive : 0 < cycleCount word) : 2 ≤ cycleCount word := by
  have := hexagon_count word proper
  omega

def faceDegree {E F : Type*} [DecidableEq E]
    (faces : F → Finset E) (mask : E → Bool) (f : F) : ℕ :=
  ((faces f).filter fun e => mask e).card

/-- Count incidences with multiplicity: parallel dual edges are retained
as distinct edge identifiers. -/
theorem sum_face_degrees {E F : Type*} [Fintype E] [Fintype F]
    [DecidableEq E] [DecidableEq F]
    (faces : F → Finset E) (mask : E → Bool)
    (twice : ∀ e, (Finset.univ.filter fun f => e ∈ faces f).card = 2) :
    (∑ f, faceDegree faces mask f) =
      2 * (Finset.univ.filter fun e => mask e).card := by
  classical
  have localCount (f : F) : faceDegree faces mask f =
      (Finset.univ.filter fun e => e ∈ faces f ∧ mask e).card := by
    unfold faceDegree
    congr 1
    ext e
    simp
  simp_rw [localCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  have each (e : E) :
      (∑ f : F, if e ∈ faces f ∧ mask e then 1 else 0 : ℕ) =
      2 * (if mask e then 1 else 0) := by
    by_cases selected : mask e
    · simpa only [selected, and_true, ↓reduceIte, mul_one, Finset.sum_boole,
        Nat.cast_id] using twice e
    · simp [selected]
  simp_rw [each, ← Finset.mul_sum]

/-- The total face-incidence count bounds the number of active bounded
faces, with one additional incidence from every pentagon. -/
theorem bounded_face_surplus {F : Type*} [DecidableEq F]
    (bounded pentagons : Finset F) (degree : F → ℕ) (edges : ℕ)
    (pentagonal : pentagons ⊆ bounded)
    (lower : ∀ f ∈ bounded,
      2 * (if degree f = 0 then 0 else 1) + (if f ∈ pentagons then 1 else 0) ≤ degree f)
    (total : ∑ f ∈ bounded, degree f ≤ 2 * edges) :
    2 * (bounded.filter fun f => degree f ≠ 0).card + pentagons.card ≤ 2 * edges := by
  classical
  have hp : bounded.filter (· ∈ pentagons) = pentagons := by
    ext f
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hf => ⟨pentagonal hf, hf⟩⟩
  have h := Finset.sum_le_sum lower
  have counts :
      (∑ f ∈ bounded, (2 * (if degree f = 0 then 0 else 1) +
        (if f ∈ pentagons then 1 else 0))) =
      2 * (bounded.filter fun f => degree f ≠ 0).card + pentagons.card := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have first : (∑ f ∈ bounded, if degree f = 0 then 0 else 1) =
        (bounded.filter fun f => degree f ≠ 0).card := by
      calc
        _ = ∑ f ∈ bounded, if degree f ≠ 0 then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro f _
          by_cases h : degree f = 0 <;> simp [h]
        _ = _ := Finset.sum_boole _ _
    rw [first]
    rw [Finset.sum_boole, hp]
    rfl
  rw [counts] at h
  exact h.trans total

end Mettapedia.GraphTheory.FourColor.KempeDefectFaceBalance
