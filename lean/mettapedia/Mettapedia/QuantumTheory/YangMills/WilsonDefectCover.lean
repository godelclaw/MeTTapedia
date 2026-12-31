import Mettapedia.ProbabilityTheory.CoverPatterns
import Mettapedia.QuantumTheory.YangMills.MaxwellAveragedBlock

/-!
# Selection of exceptional vertices on the dyadic tori

Mark a cell if it contains at least two exceptional vertices.
Among the cells with exactly one, also mark a minimum vertex cover
of their nearest-neighbour graph. Every untreated link then sees
at most one exceptional vertex. For a prescribed set of marked
cells the even torus gives a quadratic bound in the input parameter.
New errors are accounted for separately.
-/

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open Mettapedia.Combinatorics.VertexCoverSelection

namespace Mettapedia.QuantumTheory.YangMills.WilsonDefectCover
open StrongCouplingCrossing WilsonDyadicGeometry MaxwellAveragedBlock

variable {n : ℕ}

def sites (x : Site 4 n) := univ.image (cellPoint x)

theorem sites_disjoint (x y : Site 4 n) (h : x ≠ y) : Disjoint (sites x) (sites y) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨a,_,ha⟩ := mem_image.mp hi
  obtain ⟨b,_,hb⟩ := mem_image.mp hj
  exact h (congrArg Prod.fst ((cellPoint_bijective 4 n).1
    (a₁ := (x,a)) (a₂ := (y,b)) (ha.trans hb.symm)))

theorem sites_card (x : Site 4 n) : (sites x).card ≤ 16 := by
  apply card_image_le.trans
  rw [card_univ]
  simp [Cell]

private def colour (x : Site 4 (doubleIndex n)) := decide (siteParity x = 0)

private lemma flip (x : Site 4 (doubleIndex n)) (μ : Fin 4) :
    colour x ≠ colour (x + step μ) := by
  have hh : ∀ a : ZMod 2, decide (a = 0) ≠ decide (a+1 = 0) := by decide
  simp only [colour,siteParity_add,siteParity_step]
  exact hh _

def nearest (n : ℕ) : SimpleGraph (Site 4 (doubleIndex n)) where
  Adj x y := ∃ μ, y = x + step μ ∨ x = y + step μ
  symm := ⟨by rintro x y ⟨μ,h⟩; exact ⟨μ,h.symm⟩⟩
  loopless := ⟨by
    rintro x ⟨μ,h⟩
    exact flip x μ (congrArg colour (h.elim id id))⟩

private lemma two_colour (x y : Site 4 (doubleIndex n)) (h : (nearest n).Adj x y) :
    colour x ≠ colour y := by
  obtain ⟨μ,h⟩ := h
  rcases h with rfl | rfl
  · exact flip _ _
  · exact (flip _ _).symm

private def patch (x : Site 4 n) :=
  insert x ((univ.image fun μ => x + step μ) ∪ (univ.image fun μ => x - step μ))

private lemma patch_card (x : Site 4 n) : (patch x).card ≤ 9 := by
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le)) _ |>.trans ?_)
  simp

private lemma patch_neighbor (x y : Site 4 (doubleIndex n)) (h : (nearest n).Adj x y) :
    y ∈ patch x := by
  obtain ⟨μ,h⟩ := h
  apply mem_insert_of_mem
  rcases h with h | h
  · exact mem_union_left _ (mem_image.mpr ⟨μ,mem_univ _,h.symm⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨μ,mem_univ _,by rw [h,add_sub_cancel_right]⟩)

abbrev inherited (B : Finset (Site 4 (doubleIndex (doubleIndex n)))) :=
  select (nearest n) sites B

theorem untouched (B : Finset (Site 4 (doubleIndex (doubleIndex n))))
    (x : Site 4 (doubleIndex n)) (μ : Fin 4)
    (hx : x ∉ inherited B) (hy : x + step μ ∉ inherited B) :
    (sites x ∩ B).card + (sites (x + step μ) ∩ B).card ≤ 1 :=
  missed (nearest n) sites B ⟨μ,Or.inl rfl⟩ hx hy

/-- The probability hypothesis is a joint pattern estimate. It is
enough to prove the noise part conditionally on the entire input. -/
theorem pattern {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    {B : Ω → Finset (Site 4 (doubleIndex (doubleIndex n)))}
    {N : Ω → Finset (Site 4 (doubleIndex n))}
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : ∀ A S, ν.real {ω | A ⊆ B ω ∧ S ⊆ N ω} ≤ p^A.card * q^S.card)
    (T : Finset (Site 4 (doubleIndex n))) :
    ν.real {ω | T ⊆ inherited (B ω) ∪ N ω} ≤ (40000 * p^2 + q)^T.card :=
  Mettapedia.ProbabilityTheory.CoverPatterns.select_le ν two_colour sites sites_disjoint
    sites_card patch patch_card (fun _ => mem_insert_self _ _) patch_neighbor hp hq h T

theorem iteration {z : ℝ} {p q : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j)
    (h₀ : p 0 ≤ z / 80000)
    (hstep : ∀ j, p (j+1) ≤ 40000 * (p j)^2 + q j)
    (hq : ∀ j, q j ≤ z^(2^(j+1)) / 160000) (j : ℕ) :
    p j ≤ z^(2^j) / 80000 := by
  induction j with
  | zero => simpa using h₀
  | succ j ih =>
    refine (hstep j).trans ?_
    have he := pow_le_pow_left₀ (hp j) ih 2
    have hh := hq j
    rw [pow_succ (2:ℕ),pow_mul] at hh ⊢
    linarith

end Mettapedia.QuantumTheory.YangMills.WilsonDefectCover
