import Mettapedia.Combinatorics.WitnessRigidity.EdgePackingGeneric
import Mathlib.Data.Fintype.EquivFin

/-!
# One side of an arbitrary packing of straight and transposed rectangles
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgePacking
open Matrix Finset

open Equiv
variable {H J E I L V : Type*}

abbrev Side (H J E : Type*) := (H × Bool) ⊕ (J × Tri) ⊕ E

def three (i : Tri) : Bool ⊕ Unit → Tri
  | .inl b => endpoint i b
  | .inr _ => next (next i)

theorem three_bijective (i : Tri) : Function.Bijective (three i) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp [Tri]⟩
  rintro (a | _) (b | _) eq
  · fin_cases i <;> cases a <;> cases b <;> first | rfl | contradiction
  · fin_cases i <;> cases a <;> simp [three,endpoint,next] at eq
  · fin_cases i <;> cases b <;> simp [three,endpoint,next] at eq
  · rfl

noncomputable def fill (j : J → Tri) : (J × Bool) ⊕ J ≃ J × Tri :=
  (sumCongr (Equiv.refl _) (prodPUnit J).symm).trans
    ((prodSumDistrib J Bool Unit).symm.trans
      (prodCongrRight fun k => Equiv.ofBijective (three (j k)) (three_bijective _)))

theorem fill_apply (j : J → Tri) (k : J) (b : Bool) :
    fill j (.inl (k,b)) = (k,endpoint (j k) b) := rfl

noncomputable def arrange (j : J → Tri) :
    ((H × Bool) ⊕ (J × Bool)) ⊕ (J ⊕ E) ≃ Side H J E :=
  (sumAssoc _ _ _).trans (sumCongr (Equiv.refl _)
    ((sumAssoc _ _ _).symm.trans (sumCongr (fill j) (Equiv.refl _))))

noncomputable def route (g : I ≃ H ⊕ J) (h : L ≃ J ⊕ E) (j : I → Tri) :
    Ports I L ≃ Side H J E :=
  (sumCongr ((prodCongr g (Equiv.refl Bool)).trans
    (sumProdDistrib H J Bool)) h).trans (arrange fun k => j (g.symm (.inr k)))

theorem route_left (g : I ≃ H ⊕ J) (h : L ≃ J ⊕ E) (j : I → Tri)
    {i : I} {k : H} (e : g i = .inl k) (b : Bool) :
    route g h j (.inl (i,b)) = .inl (k,b) := by
  change arrange (fun k => j (g.symm (.inr k)))
    (.inl (sumProdDistrib H J Bool (g i,b))) = _
  rw [e]
  rfl

theorem route_right (g : I ≃ H ⊕ J) (h : L ≃ J ⊕ E) (j : I → Tri)
    {i : I} {k : J} (e : g i = .inr k) (b : Bool) :
    route g h j (.inl (i,b)) = .inr (.inl (k,endpoint (j i) b)) := by
  change arrange (fun k => j (g.symm (.inr k)))
    (.inl (sumProdDistrib H J Bool (g i,b))) = _
  rw [e]
  change Sum.inr (Sum.inl (k,endpoint (j (g.symm (.inr k))) b)) = _
  rw [← e,g.symm_apply_apply]

end Mettapedia.Combinatorics.WitnessRigidity.EdgePacking
