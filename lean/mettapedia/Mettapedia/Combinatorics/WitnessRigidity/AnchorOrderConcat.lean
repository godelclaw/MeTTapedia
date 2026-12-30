import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderCount

/-!
# A product of priced lists yields a priced list
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}

variable {I : Type*} [Fintype I]

theorem Normal.diagonal (hc : Normal c) (x : I → X) : bill c x x = 0 := by
  simp [bill,hc _]

theorem pay {g : (I → X) → K} (hg : Proper (Dangerous R c I) g)
    {x y : I → X} (hr : Power I R x y) (he : g x = g y) (hne : x ≠ y) :
    0 < bill c x y := lt_of_not_ge (fun hh => hne (hg _ _ ⟨hr,hh⟩ he))

theorem Normal.nonnegative (hc : Normal c) {g : (I → X) → K}
    (hg : Proper (Dangerous R c I) g) {x y : I → X} (hr : Power I R x y)
    (he : g x = g y) : 0 ≤ bill c x y := by
  by_cases hn : x = y
  · rw [hn,hc.diagonal]
  exact (pay hg hr he hn).le

theorem join {L : Type*} {f : (Fin n → X) → K} {g : (Fin m → X) → L}
    (hc : Normal c) (hf : Proper (Dangerous R c (Fin n)) f)
    (hg : Proper (Dangerous R c (Fin m)) g) :
    Proper (Dangerous R c (Fin (n+m)))
      (fun x => (f (x ∘ Fin.castAdd m),g (x ∘ Fin.natAdd n))) := by
  intro x y he hh
  have ha : Power (Fin n) R (x ∘ Fin.castAdd m) (y ∘ Fin.castAdd m) := fun _ => he.1 _
  have hb : Power (Fin m) R (x ∘ Fin.natAdd n) (y ∘ Fin.natAdd n) := fun _ => he.1 _
  have hs : bill c (x ∘ Fin.castAdd m) (y ∘ Fin.castAdd m) +
      bill c (x ∘ Fin.natAdd n) (y ∘ Fin.natAdd n) ≤ 0 := by
    have := he.2
    rw [bill,Fin.sum_univ_add] at this
    exact this
  obtain ⟨hu,hv⟩ := Prod.mk.inj hh
  have hs₁ := hc.nonnegative hf ha hu
  have hs₂ := hc.nonnegative hg hb hv
  have hl := hf _ _ ⟨ha,by linarith⟩ hu
  have hr := hg _ _ ⟨hb,by linarith⟩ hv
  funext i
  cases i using Fin.addCases with
  | left i => exact congrFun hl i
  | right i => exact congrFun hr i

theorem submul [Fintype X] (R : X → X → Prop) (hc : Normal c) (n m : ℕ) :
    cost R c (n+m) ≤ cost R c n * cost R c m := by
  obtain ⟨f,hf⟩ := realize (Dangerous R c (Fin n))
  obtain ⟨g,hg⟩ := realize (Dangerous R c (Fin m))
  simpa only [cost,Fintype.card_prod,Fintype.card_fin] using upper (join hc hf hg)

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
