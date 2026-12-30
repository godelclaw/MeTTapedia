import Mettapedia.Combinatorics.WitnessRigidity.AddressMixSplice
import Mettapedia.Combinatorics.WitnessRigidity.AddressMixDouble

/-!
# Additive phases of a scan
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AddressMix
open Finset CrossRead
open scoped Classical

noncomputable section

variable {I J A X : Type} [AddCommGroup X]

def order (I J : Type) [Fintype I] [Fintype J] : List (I ⊕ J) :=
  (univ.toList.map Sum.inl) ++ (univ.toList.map Sum.inr)

theorem clean (I J : Type) [Fintype I] [Fintype J] : (order I J).Nodup := by
  rw [order,List.nodup_append]
  exact ⟨(nodup_toList _).map Sum.inl_injective,
    (nodup_toList _).map Sum.inr_injective,by simp⟩

theorem length (I J : Type) [Fintype I] [Fintype J] :
    (order I J).length = Fintype.card I + Fintype.card J := by simp [order]

theorem fold (L : List I) (hl : L.Nodup) (e : I → J)
    (f : A → J → A) (v : X → A) (w : I → X) (x : Bits I)
    (he : ∀ i y, f (v y) (e i) = v (y + if x i then w i else 0)) (a : X) :
    (L.map e).foldl f (v a) = v (a + sumBits w L.toFinset x) := by
  induction L generalizing a with
  | nil => simp [sumBits]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [List.map_cons,List.foldl_cons,he,ih hl,add_assoc]
    simp [sumBits,hi]

theorem all_sites [Fintype I] (e : I → J)
    (f : A → J → A) (v : X → A) (w : I → X) (x : Bits I)
    (he : ∀ i y, f (v y) (e i) = v (y + if x i then w i else 0)) :
    (univ.toList.map e).foldl f (v 0) = v (sumBits w univ x) := by
  simpa using fold univ.toList (nodup_toList _) e f v w x he 0

end

end Mettapedia.Combinatorics.WitnessRigidity.AddressMix
