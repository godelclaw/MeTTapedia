import Mettapedia.Combinatorics.WitnessRigidity.PriceRegisterHamming

/-!
# A charge for a prefix removes exactly its contribution to the representative count
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PriceRegister
open Finset Priced SpokeFit TropicalMenu
open scoped Classical

variable {W : Type*} {n m : ℕ} {u v x : Fin n → W} {tag : (Fin n → W) → ℕ}
variable [Fintype W]

noncomputable def prefixId (m n : ℕ) (u : Fin (m+n) → W) :=
  ((Fintype.equivFin (Fin m → W)) (u ∘ Fin.castAdd n)).val

theorem prefix_eq {a b : Fin (m+n) → W} :
    prefixId m n a = prefixId m n b ↔ a ∘ Fin.castAdd n = b ∘ Fin.castAdd n := by
  unfold prefixId
  exact ⟨fun h => (Fintype.equivFin _).injective (Fin.ext h),
    fun h => by rw [h]⟩

theorem prefix_bound (W : Type*) [Fintype W] (m n : ℕ) :
    width (repeatTest full (m+n)) (bill (prefixId (W := W) m n)) univ ≤ Fintype.card W ^ n := by
  apply width_le_iff.mpr
  intro s _ h
  let f (u : s) := u.val ∘ Fin.natAdd m
  have inj : Function.Injective f := by
    intro a b eq
    have fst := prefix_eq.mp (PriceRegister.private_iff.mp h _ a.property _ b.property)
    apply Subtype.ext
    funext j
    cases j using Fin.addCases with
    | left i => exact congrFun fst i
    | right i => exact congrFun eq i
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f inj

theorem prefix_exact (W : Type*) [Fintype W] [Nonempty W] (m n : ℕ) :
    width (repeatTest full (m+n)) (bill (prefixId (W := W) m n)) univ = Fintype.card W ^ n := by
  apply le_antisymm (prefix_bound W m n)
  let a := fun _ : Fin m => Classical.arbitrary W
  let f : (Fin n → W) → (Fin (m+n) → W) := Fin.append a
  have inj : Function.Injective f := by
    intro u v e
    funext i
    simpa [f] using congrFun e (Fin.natAdd m i)
  have same (u) : f u ∘ Fin.castAdd n = a := by ext; simp [f]
  have h : Private (repeatTest full (m+n)) (bill (prefixId m n)) (univ.image f) := by
    apply PriceRegister.private_iff.mpr
    intro u hu v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact prefix_eq.mpr ((same i).trans (same j).symm)
  simpa only [card_image_of_injective _ inj,card_univ,Fintype.card_fun,Fintype.card_fin] using
    card_le_width (subset_univ _) h

theorem base (W : Type*) [Fintype W] (n : ℕ) :
    copies full (mismatch (W := W)) n = Fintype.card W ^ n := by
  have e : Private (repeatTest full n) (total (mismatch (W := W)) n) univ := by
    intro u _
    refine ⟨u,fun _ => trivial,fun v _ _ le => ?_⟩
    by_contra ne
    exact (diff ne).not_ge (le.trans_eq (same u))
  simpa [copies,Fintype.card_fun] using Priced.maximal_iff.mpr e

theorem rank_full (tag : (Fin n → W) → ℕ) :
    rank (repeatTest full n) (bill tag) = Fintype.card W ^ n := by
  have eq : rank (repeatTest full n) (bill tag) =
      tropical full (mismatch (W := W)) n := by
    unfold bill shift tropical
    simpa only [add_zero] using
      offsets (R := repeatTest full n) (p := total mismatch n) (charge tag) (fun _ => 0)
  rw [eq]
  apply le_antisymm
  · obtain ⟨_,_,a⟩ := TropicalMenu.maximal (repeatTest full n) (total (mismatch (W := W)) n)
    obtain ⟨_,l⟩ := minor_iff.mp a
    simpa only [tropical,Fintype.card_fun,Fintype.card_fin] using
      Fintype.card_le_of_injective _ l.rows
  exact le_trans (base W n).ge base_bound

end Mettapedia.Combinatorics.WitnessRigidity.PriceRegister
