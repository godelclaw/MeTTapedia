import Mettapedia.Combinatorics.WitnessRigidity.PortLineTest
import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphKernel

/-!
# Cancel the padded slots before measuring neighbor parity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
open Finset CrossRead PortLine TripleCNF SkipLaw
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I A : Type*} {n : ℕ} {s : Slots I I n} {G : I → I → Prop}
variable {x : Bits I} {d y : I → Bits A}

theorem parity_add (u v : Word n) (k : Fin (n+1)) :
    xor (parity u k) (parity v k) = parity (add u v) k := by
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    rw [parity_step,parity_step,parity_step,← ih]
    change xor (xor _ _) (xor _ _) = xor (xor _ _) (xor (u k) (v k))
    cases parity u k.castSucc <;> cases parity v k.castSucc <;> cases u k <;> cases v k <;> decide

variable [Fintype I]

def neighborBit (G : I → I → Prop) (i : I) (z : Bits I) :=
  decide (((nb G i).filter (fun j => z j = true)).card % 2 = 1)

theorem scan_change (hs : Listing s G) (i : I) (u v : Bits I) :
    xor (parity (word s u i) (Fin.last n)) (parity (word s v i) (Fin.last n)) =
      neighborBit G i (add u v) := by
  rw [parity_add]
  unfold parity neighborBit
  suffices hh : (marked (add (word s u i) (word s v i)) (Fin.last n)).card =
      ((nb G i).filter (fun j => add u v j = true)).card by rw [hh]
  have hp (t) (ht : t ∈ marked (add (word s u i) (word s v i)) (Fin.last n)) :
      s i t = some ((s i t).getD i) := by
    cases he : s i t
    · simp [marked,add,word,he,sample] at ht
    rfl
  apply card_bij (fun t _ => (s i t).getD i)
  · intro t ht
    refine mem_filter.mpr ⟨mem_nb.mpr ((hs.lists i _).mp ⟨t,hp t ht⟩),?_⟩
    cases he : s i t <;> simp [marked,add,word,sample,he] at ht ⊢
    exact ht
  · intro t ht k hk he
    exact hs.once i _ _ _ (hp t ht) (he.symm ▸ hp k hk)
  intro j hj
  obtain ⟨hg,ha⟩ := mem_filter.mp hj
  obtain ⟨t,ht⟩ := (hs.lists i j).mpr (mem_nb.mp hg)
  exact ⟨t,by simpa [marked,add,word,sample,ht] using ha,by simp [ht]⟩

theorem graph_linear (G : I → I → Prop) : Linear (neighborBit G) := by
  obtain ⟨s,hs⟩ := listing (G := G) (m := Fintype.card I) (fun _ => card_le_univ _)
  intro i u v
  have he (z) := scan_change hs i z (origin I)
  simp only [add_origin] at he
  rw [← scan_change hs,← he,← he]
  generalize parity (word s u i) _ = a
  generalize parity (word s v i) _ = b
  generalize parity (word s (origin I) i) _ = c
  cases a <;> cases b <;> cases c <;> decide

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
