import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderLayout

/-!
# Pairing opposite deviations at shared point labels
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open Filter Topology SpokeFit PatternRate

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}


variable {H I : Type*}

variable {P : Type*} [LinearOrder P]

namespace Layout

variable [Fintype H] [Fintype P] (L : Layout H P)

theorem internal (i : H) (p q : P) (A d : ℝ) :
    L.frame.price A d (i,p) (i,q) =
      (if p = q then 0 else if L.good i p q then 2 else -d) +
        Frame.scale (H × P) A * (L.offset i p q : ℝ) := by
  simp [Frame.price,Frame.base,frame]

theorem paired {i j : H} {p q : P} (hne : p ≠ q)
    (hg : L.good i p q ↔ ¬L.good j p q) (hs : L.swap i p q ↔ ¬L.swap j p q)
    (A d : ℝ) :
    L.frame.price A d (i,p) (i,q) + L.frame.price A d (j,p) (j,q) = 2-d := by
  rw [L.internal,L.internal,ite_eq_right hne,ite_eq_right hne]
  have he : L.offset i p q = -L.offset j p q := by
    by_cases h : L.swap j p q <;> simp [offset,hs,h]
  rw [he,Int.cast_neg]
  by_cases h : L.good j p q <;> simp [hg,h] <;> ring

theorem code {i j : H} {D : Finset P}
    (hg : ∀ p ∈ D, ∀ q ∈ D, p ≠ q → (L.good i p q ↔ ¬L.good j p q))
    (hs : ∀ p ∈ D, ∀ q ∈ D, p ≠ q → (L.swap i p q ↔ ¬L.swap j p q))
    (A : ℝ) :
    D.card ≤ alpha (full (H × P)) (L.frame.price A 1) 2 := by
  let f (p : P) : Fin 2 → H × P := ![(i,p),(j,p)]
  have hi : Function.Injective f := by
    intro x y he
    exact congrArg Prod.snd (congrFun he 0)
  rw [← card_image_of_injective D hi]
  apply Stable.le
  intro x hx y hy he
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  by_cases hn : p = q
  · rw [hn]
  have hl := he.2
  rw [bill,Fin.sum_univ_two] at hl
  have hh : L.frame.price A 1 (i,p) (i,q) + L.frame.price A 1 (j,p) (j,q) ≤ 0 := hl
  linarith [L.paired hn (hg p hp q hq hn) (hs p hp q hq hn) A 1]

end Layout
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
