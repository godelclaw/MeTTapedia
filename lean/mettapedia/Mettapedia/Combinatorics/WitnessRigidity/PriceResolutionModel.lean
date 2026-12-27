import Mettapedia.Combinatorics.WitnessRigidity.TropicalMenuCapacity

/-!
# Representative families with a fixed positive margin
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PriceResolution
open Finset Priced SpokeFit TropicalMenu PatternRate
open scoped Classical

variable {I W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w : I → W} {x : I → X} {δ : ℝ} {n m k : ℕ}

def Gap (R : W → X → Prop) (p : W → X → ℝ) (δ : ℝ) (w : I → W) (x : I → X) :=
  (∀ i, R (w i) (x i)) ∧ ∀ i j, R (w j) (x i) → j ≠ i →
    p (w i) (x i) + δ ≤ p (w j) (x i)

theorem Gap.localize (e : Gap R p δ w x) (h : 0 < δ) : Local R p w x 0 :=
  ⟨e.1,fun i j r ne => by
    simpa using lt_of_lt_of_le (lt_add_of_pos_right _ h) (e.2 i j r ne)⟩

theorem finite_gap [Fintype I] (e : Local R p w x 0) : ∃ δ, 0 < δ ∧ Gap R p δ w x := by
  let s := univ.filter (fun a : I × I => R (w a.2) (x a.1) ∧ a.2 ≠ a.1)
  let d := fun a : I × I => p (w a.2) (x a.1) - p (w a.1) (x a.1)
  by_cases ne : s.Nonempty
  · obtain ⟨a,m,small⟩ := exists_min_image _ d ne
    obtain ⟨r,n⟩ := (mem_filter.mp m).2
    have pos : 0 < d a := sub_pos.mpr (by simpa using e.2 _ _ r n)
    exact ⟨_,pos,e.1,fun i j ok h => (le_sub_iff_add_le'.mp
      (small (i,j) (mem_filter.mpr ⟨mem_univ _,ok,h⟩)))⟩
  exact ⟨1,one_pos,e.1,fun i j ok h =>
    (ne ⟨(i,j),mem_filter.mpr ⟨mem_univ _,ok,h⟩⟩).elim⟩

variable [Fintype W]

noncomputable def stable (R : W → X → Prop) (p : W → X → ℝ) (δ : ℝ) :=
  Nat.findGreatest (fun n => ∃ (w : Fin n → W) (x : Fin n → X), Gap R p δ w x)
    (Fintype.card W)

theorem attain (R : W → X → Prop) (p : W → X → ℝ) (δ : ℝ) :
    ∃ (w : Fin (stable R p δ) → W) (x : Fin (stable R p δ) → X), Gap R p δ w x := by
  refine Nat.findGreatest_spec
    (P := fun n => ∃ (w : Fin n → W) (x : Fin n → X), Gap R p δ w x)
    (Nat.zero_le _) ?_
  exact ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem Gap.bound [Fintype I] (e : Gap R p δ w x) (h : 0 < δ) :
    Fintype.card I ≤ stable R p δ := by
  let f := (Fintype.equivFin I).symm
  exact Nat.le_findGreatest (Fintype.card_le_of_injective w (e.localize h).rows)
    ⟨w ∘ f,x ∘ f,fun i => e.1 _,fun i j r n => e.2 _ _ r (fun k => n (f.injective k))⟩

theorem stable_le (h : 0 < δ) : stable R p δ ≤ width R p univ := by
  obtain ⟨_,_,a⟩ := attain R p δ
  simpa only [Fintype.card_fin] using (a.localize h).bound

theorem recover (R : W → X → Prop) (p : W → X → ℝ) :
    ∃ δ, 0 < δ ∧ stable R p δ = width R p univ := by
  obtain ⟨_,_,a⟩ := realize R p
  obtain ⟨_,h,e⟩ := finite_gap a
  exact ⟨_,h,le_antisymm (stable_le h) (by simpa only [Fintype.card_fin] using e.bound h)⟩

end Mettapedia.Combinatorics.WitnessRigidity.PriceResolution
