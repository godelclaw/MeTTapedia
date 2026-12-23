import Mettapedia.Combinatorics.WitnessRigidity.PairedTransportSample

/-!
# A common plan can collect at most one agreement per center
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PairedTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport
open scoped Classical


variable {I X : Type*} [Fintype I] [Fintype X]

def Simple (σ : Palette I X) := ∀ x, Function.Injective (fun i => σ i x)

variable {σ : Palette I X} {a b u v : Finset X}

omit [Fintype X] in
theorem different [Nonempty I] (hu : nb σ a ⊆ u) (hv : nb σ b ⊆ v)
    (hd : Disjoint u v) : Disjoint a b := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact disjoint_left.mpr fun _ h h' => disjoint_left.mp hd (hu (mem_nb _ h i)) (hv (mem_nb _ h' i))

omit [Fintype X] [Fintype I] in
theorem Simple.hit (h : Simple σ) (x y : Bool × X) (hne : x ≠ y)
    (i j : I) (hi : reading σ i x = reading σ i y)
    (hj : reading σ j x = reading σ j y) : i = j := by
  rcases x with ⟨c,x⟩
  rcases y with ⟨d,y⟩
  cases c <;> cases d <;> simp [reading,Equiv.eq_symm_apply,Equiv.symm_apply_eq] at hi hj hne
  · exact (hne hi).elim
  · exact h x (hi.trans hj.symm)
  · exact h y (hi.symm.trans hj)
  · exact (hne hi).elim

omit [Fintype X] in
theorem Simple.charge (h : Simple σ) (hab : Disjoint a b) (hd : Disjoint u v)
    (x y : Bool × X) (hx : x ∈ group a v) (hy : y ∈ group b u) :
    (Fintype.card I : ℝ) - center x - center y ≤ price (views σ) x y := by
  have hn : x ≠ y := by
    rintro rfl
    rcases x with ⟨c,x⟩
    cases c
    · exact disjoint_left.mp hab ((in_group _ _ _).1.mp hx) ((in_group _ _ _).1.mp hy)
    exact disjoint_left.mp hd ((in_group _ _ _).2.mp hy) ((in_group _ _ _).2.mp hx)
  have he : (Fintype.card I : ℝ) - 1 ≤ price (views σ) x y := by
    let p : Bool × X → ℝ := fun z => if z = x then 1 else 0
    let q : Bool × X → ℝ := fun z => if z = y then 1 else 0
    have hu : UniqueHit (Z := fun _ => X) (reading σ) (reading σ) p q := by
      intro z w hz hw
      have hz' : z = x := by by_contra hb; simp [p,hb] at hz
      have hw' : w = y := by by_contra hb; simp [q,hb] at hw
      subst z w
      exact h.hit x y hn
    exact hu.lower x y (by simp [p]) (by simp [q])
  rcases x with ⟨c,x⟩
  rcases y with ⟨d,y⟩
  cases c <;> cases d <;> simp [center]
  · linarith
  · linarith
  · linarith
  simp at hn
  simp [price,total,views,miss,reading,hn]

end Mettapedia.Combinatorics.WitnessRigidity.PairedTransport
