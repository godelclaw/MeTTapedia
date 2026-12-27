import Mettapedia.Combinatorics.WitnessRigidity.FourPlaceUpper
import Mettapedia.Combinatorics.WitnessRigidity.FourPlaceBalanced

/-!
# The full polynomial border obstruction in size four
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FourPlace
open Finset Equiv EdgeRank PlaceArc
open scoped Classical

variable {K : Type*} [Field K]

theorem forces : Forces Letter := by
  intro w h p
  let u := fun i => decide (w (p * perm i) = w p)
  have anchorEq : u 0 = true := by simp [u,anchor]
  have ok (i : Index) : test u i := by
    have sq := squares i
    unfold test
    unfold squareAt at sq
    rcases e : quad i with ⟨a,b,c,d⟩
    rw [e] at sq
    have q := h _ _ _ _ (left_square p sq)
    dsimp only [u]
    rcases q with ⟨l,r⟩|⟨l,r⟩
    · left
      simp [l,r]
    · right
      simp [l,r]
  obtain ⟨i,hi⟩ := upper u anchorEq (fun j _ => ok j)
  have face := faces i
  unfold fixed at hi
  unfold faceAt at face
  obtain ⟨a,b,c,d,e,f,eq⟩ : ∃ a b c d e f, six i = (a,b,c,d,e,f) := by
    rcases eq : six i with ⟨a,b,c,d,e,f⟩
    exact ⟨a,b,c,d,e,f,rfl⟩
  rw [eq] at hi face
  exact ⟨_,_,_,_,_,_,left_face p face,by simpa only [u,decide_eq_true_eq] using hi⟩

theorem excluded (odd : (2 : K) ≠ 0) : ¬ Border (Fin 2) (signValue K (Y := Letter)) :=
  PlaceArc.excluded forces odd

theorem poles {F : Type*} [Field F] (B : ValuationSubring F) (c : Perm Letter → B)
    (u : Fin 2 → Letter → Letter → F) (b : Fin 2 → F)
    (exp : Expansion (B.subtype ∘ c) u b)
    (odd : (2 : IsLocalRing.ResidueField B) ≠ 0)
    (limit : ∀ i, IsLocalRing.residue B (c i) = signValue (IsLocalRing.ResidueField B) i) :
    False :=
  PlaceArc.poles forces B c u b exp odd limit

end Mettapedia.Combinatorics.WitnessRigidity.FourPlace
