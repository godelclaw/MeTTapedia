import Mettapedia.Combinatorics.WitnessRigidity.TropicalMenuModel

/-!
# Tropical rank is exactly the maximum representative count after row shifts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TropicalMenu
open Finset Priced SpokeFit PatternRate CostDual
open scoped Classical

variable {I W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w : I → W} {x : I → X} {q : I → ℝ} {ε : ℝ} {n m k : ℕ}
variable [Fintype W]

noncomputable def rank (R : W → X → Prop) (p : W → X → ℝ) : ℕ :=
  Nat.findGreatest (fun n => ∃ (w : Fin n → W) (x : Fin n → X), Minor R p w x)
    (Fintype.card W)

theorem maximal (R : W → X → Prop) (p : W → X → ℝ) :
    ∃ (w : Fin (rank R p) → W) (x : Fin (rank R p) → X), Minor R p w x := by
  refine Nat.findGreatest_spec (P := fun n => ∃ (w : Fin n → W) (x : Fin n → X), Minor R p w x)
    (Nat.zero_le _) ?_
  exact ⟨Fin.elim0,Fin.elim0,minor_iff.mpr ⟨0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩

theorem Minor.bound {w : Fin n → W} {x : Fin n → X} (h : Minor R p w x) :
    n ≤ rank R p := by
  obtain ⟨q,a⟩ := minor_iff.mp h
  exact Nat.le_findGreatest (by simpa using Fintype.card_le_of_injective w a.rows) ⟨w,x,h⟩

def shift (p : W → X → ℝ) (u : W → ℝ) (w : W) (x : X) := p w x + u w

theorem local_iff {u : W → ℝ} :
    n ≤ width R (shift p u) univ ↔
      ∃ (w : Fin n → W) (x : Fin n → X), Local R p w x (u ∘ w) := by
  constructor
  · intro h
    obtain ⟨s,_,size,f⟩ := le_width_iff.mp h
    let e : Fin n ≃ s := (Fintype.equivFinOfCardEq (by simpa using size)).symm
    let v : Fin n → W := fun i => e i
    choose y diag uniq using fun i => f (v i) (e i).property
    refine ⟨v,y,diag,fun i j r ne => lt_of_not_ge (fun bad => ne ?_)⟩
    exact e.injective (Subtype.ext (uniq i _ (e j).property r bad))
  rintro ⟨v,y,a⟩
  apply le_width_iff.mpr
  refine ⟨univ.image v,subset_univ _,by rw [card_image_of_injective _ a.rows,card_univ,
    Fintype.card_fin],?_⟩
  intro b hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp hb
  refine ⟨y i,a.1 i, fun z hz g le => ?_⟩
  obtain ⟨j,_,rfl⟩ := mem_image.mp hz
  exact congrArg v (by by_contra ne; exact (a.2 i j g ne).not_ge le)

theorem shift_bound (u : W → ℝ) : width R (shift p u) univ ≤ rank R p := by
  obtain ⟨_,_,a⟩ := (local_iff (R := R) (p := p) (u := u)).mp le_rfl
  exact a.minor.bound

theorem base_bound : width R p univ ≤ rank R p := by
  have e : shift p 0 = p := by ext; simp [shift]
  simpa only [e] using shift_bound (R := R) (p := p) 0

theorem sharp (R : W → X → Prop) (p : W → X → ℝ) :
    ∃ u, width R (shift p u) univ = rank R p := by
  obtain ⟨w,x,h⟩ := maximal R p
  obtain ⟨q,a⟩ := minor_iff.mp h
  let u := Function.extend w q 0
  have eq : u ∘ w = q := funext (fun i => a.rows.extend_apply q 0 i)
  exact ⟨u,le_antisymm (shift_bound _) (local_iff.mpr ⟨w,x,eq.symm ▸ a⟩)⟩

end Mettapedia.Combinatorics.WitnessRigidity.TropicalMenu
