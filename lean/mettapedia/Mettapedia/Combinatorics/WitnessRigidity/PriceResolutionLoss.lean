import Mettapedia.Combinatorics.WitnessRigidity.PriceResolutionRate

/-!
# Grouping continuation costs by the comparisons they preserve
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PriceResolution
open Finset Priced SpokeFit TropicalMenu PatternRate
open scoped Classical

open Filter Topology
variable {I W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w : I → W} {x : I → X} {δ : ℝ} {n m k : ℕ}
variable [Fintype W] {b : ℝ}

/-- Only comparisons at a gap of at least δ must survive the change in
prices. Distinct groups need not agree on any comparison. -/
def Preserves (R : W → X → Prop) (p q : W → X → ℝ) (δ : ℝ) (c : W → I) :=
  ∀ u v x, c u = c v → R u x → R v x → p u x + δ ≤ p v x → q u x < q v x

theorem Preserves.loss [Fintype I] {c : W → I} {q : W → X → ℝ}
    (e : Preserves R p q δ c) :
    stable R p δ ≤ Fintype.card I * width R q univ := by
  obtain ⟨w,x,a⟩ := attain R p δ
  by_contra! h
  have cmp : (univ : Finset I).card * width R q univ <
      (univ : Finset (Fin (stable R p δ))).card := by simpa using h
  obtain ⟨v,_,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun i _ => mem_univ (c (w i))) cmp
  let s := univ.filter (fun i => c (w i) = v)
  have col (i : s) : c (w i) = v := (mem_filter.mp i.property).2
  have family : Local R q (fun i : s => w i) (fun i => x i) 0 := by
    refine ⟨fun i => a.1 _,fun i j r ne => ?_⟩
    simpa using e _ _ _ ((col i).trans (col j).symm) (a.1 i) r
      (a.2 _ _ r (fun k => ne (Subtype.ext k)))
  exact many.not_ge (by simpa only [s,Fintype.card_coe] using family.bound)

omit [Fintype W] in
theorem offsets {u : W → ℝ} {v : X → ℝ} {c : W → I}
    (same : ∀ a b, c a = c b → u a - u b < δ) :
    Preserves R p (fun a x => p a x + u a + v x) δ c := by
  intro a b x h _ _ le
  linarith [same a b h]

omit [Fintype W] in
theorem bucket (u : W → ℝ) (h : 0 < δ) (a : ℝ)
    (bound : ∀ w, a ≤ u w ∧ u w ≤ a + k * δ) :
    ∃ c : W → Fin (k+1), ∀ i j, c i = c j → u i - u j < δ := by
  let f (i) := (u i - a)/δ
  have up (i) : ⌊f i⌋₊ ≤ k := Nat.floor_le_of_le
    ((div_le_iff₀ h).mpr (by linarith [(bound i).2]))
  refine ⟨fun i => ⟨⌊f i⌋₊,Nat.lt_succ_of_le (up i)⟩,fun i j e => ?_⟩
  have eq : ⌊f i⌋₊ = ⌊f j⌋₊ := congrArg Fin.val e
  have lo : (⌊f j⌋₊ : ℝ) ≤ f j :=
    Nat.floor_le (div_nonneg (sub_nonneg.mpr (bound j).1) h.le)
  have hi := Nat.lt_floor_add_one (f i)
  rw [eq] at hi
  have lt : (u i - a)/δ < (u j - a)/δ + 1 := hi.trans_le (add_le_add_left lo _)
  rw [div_add_one h.ne',div_lt_div_iff_of_pos_right h] at lt
  linarith

end Mettapedia.Combinatorics.WitnessRigidity.PriceResolution
