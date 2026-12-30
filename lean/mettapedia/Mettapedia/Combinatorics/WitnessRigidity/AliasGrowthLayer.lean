import Mettapedia.Combinatorics.WitnessRigidity.AliasGrowthGraph

/-!
# Each central layer contains at most two words per residual function
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AliasGrowth
open Finset CrossRead ResidualMemory SkipProgram
open scoped Classical

noncomputable section

variable {I J Q : Type*} [Fintype J] {k : ℕ} {x y z : Bits I}
variable {c : Bits I → Bits J} {U V : Finset J} {p q r : Bits J}

variable {M : Machine (I ⊕ J) Q} {t s : ℕ} {j : J}
variable {f : Test (I ⊕ J)}

theorem one_more (M : Machine (I ⊕ J) Q) (w : Bits (I ⊕ J)) (t : ℕ) :
    (used M w (t+1)).card ≤ (used M w t).card + 1 := by
  have hh (j : J) (hj : j ∈ used M w (t+1)) :
      j ∈ used M w t ∨ M.query (atState M w t) = some (Sum.inr j) := by
    have hu := used_iff.mp hj
    unfold seen at hu
    obtain ⟨n,hn,he⟩ := (first_time ..).mp hu
    by_cases h : n < t
    · exact .inl (used_iff.mpr ((first_time ..).mpr ⟨n,h,he⟩))
    obtain rfl : n = t := by omega
    exact .inr he
  cases h : M.query (atState M w t) with
  | none =>
    apply le_trans (card_le_card (t := used M w t) ?_) (Nat.le_succ _)
    intro j hj
    simpa [h] using hh j hj
  | some i =>
    cases i with
    | inl i =>
      apply le_trans (card_le_card (t := used M w t) ?_) (Nat.le_succ _)
      intro j hj
      simpa [h] using hh j hj
    | inr i =>
      apply le_trans (card_le_card ?_) (card_insert_le i (used M w t))
      intro j hj
      simpa [h,eq_comm,or_comm] using hh j hj

theorem visits (h : Wins M = graph c) (x : Bits I) {u : ℕ} (hu : u ≤ Fintype.card J) :
    ∃ t, (used M (word c x) t).card = u := by
  obtain ⟨n,hn⟩ := covers h x
  have he : u ≤ (used M (word c x) n).card := by rwa [hn,card_univ]
  clear hn
  induction n with
  | zero =>
    exact ⟨0,by simp [used,seen,SkipProgram.read] at he ⊢;omega⟩
  | succ n ih =>
    by_cases hn : u ≤ (used M (word c x) n).card
    · exact ih hn
    have := one_more M (word c x) n
    exact ⟨n+1,by omega⟩

def layer (M : Machine (I ⊕ J) Q) (c : Bits I → Bits J) (k : ℕ)
    (t : Fin (k+1) × Bits I → ℕ) (u : Fin (k+1) × Bits I) :=
  after M (word c u.2) (t u)

theorem thin (h : Wins M = graph c) (hc : Middle c k)
    (t : Fin (k+1) × Bits I → ℕ)
    (ht : ∀ u, (used M (word c u.2) (t u)).card = 2*k + u.1.val)
    (A : Finset (Fin (k+1) × Bits I))
    (ha : ∀ u ∈ A, ∀ v ∈ A, layer M c k t u = layer M c k t v) :
    A.card ≤ 2 := by
  by_cases hn : A.Nonempty
  · obtain ⟨u,hu⟩ := hn
    let W (v : Fin (k+1) × Bits I) := used M (word c v.2) (t v)
    have hw (v) (hv : v ∈ A) : W v = W u := support_eq h (ha v hv u hu)
    have hi : Set.InjOn (fun u : Fin (k+1) × Bits I => u.2) (↑A) := by
      intro v hv w hh he
      have hh' : W v = W w := (hw v hv).trans (hw w hh).symm
      have hl := congrArg Finset.card hh'
      unfold W at hl
      rw [ht,ht] at hl
      exact Prod.ext (Fin.ext (Nat.add_left_cancel hl)) he
    have hh : (W u).card = 2*k + u.1.val := ht u
    rw [← card_image_of_injOn hi]
    apply hc.two (U := W u) (V := (W u)ᶜ) (by omega)
    · rw [card_compl,hc.1]
      omega
    intro x hx y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hh,rfl⟩ := mem_image.mp hy
    rw [← hw v hv]
    exact cross h hc (ha v hv w hh)
  simp [not_nonempty_iff_eq_empty.mp hn]

end

end Mettapedia.Combinatorics.WitnessRigidity.AliasGrowth
