import Mettapedia.Combinatorics.WitnessRigidity.RootPackingFrame

/-!
# Maximal feasible segments just before a specified point
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RootPacking
open Finset
open scoped Classical

variable {X I : Type*}

noncomputable section

structure Segment (G : System I X) (t : I → ℕ) (K : Parts I X)
    (i : I) (b : X) (S : Finset X) : Prop where
  ok : G.ok i S
  sub : K i ⊆ S
  missing : b ∉ S
  last : G.ok i (insert b S)
  extend : ∃ P, Completion G t K P ∧ insert b S ⊆ P i

variable {G : System I X} {P A K : Parts I X} {i j r : I} {S T : Finset X} {a b : X}
    {t : I → ℕ}

theorem Segment.bound (s : Segment G t K i b S) : S.card < t i := by
  obtain ⟨P,p,h⟩ := s.extend
  have he := card_le_card h
  rw [card_insert_of_notMem s.missing,p.size] at he
  exact he

theorem Segment.advance (s : Segment G t K i b S)
    (p : Completion G t K P) (hs : insert b S ⊆ P i)
    (ha : Free P a) (hr : G.ok i (insert a S))
    (hc : S.card + 1 < t i) : Segment G t K i b (insert a S) := by
  have hae : a ≠ b := by
    rintro rfl
    exact ha i (hs (mem_insert_self _ _))
  have ho : a ∉ insert b S := fun he => ha i (hs he)
  have hh := G.persist hr s.last (subset_insert _ _)
  refine ⟨hr,s.sub.trans (subset_insert _ _),by simp [Ne.symm hae,s.missing],?_,?_⟩
  · rwa [insert_comm]
  have hl : (insert a (insert b S)).card ≤ t i := by
    rw [card_insert_of_notMem ho,card_insert_of_notMem s.missing]
    exact hc
  obtain ⟨T,ht,h₁,h₂,h₃⟩ := G.enlarge hh (p.ok i) hl (p.size i).ge
  have h₄ : T ⊆ insert a (P i) :=
    h₂.trans (union_subset (insert_subset (mem_insert_self _ _) (hs.trans (subset_insert _ _)))
      (subset_insert _ _))
  have h₅ := s.sub.trans ((subset_insert b S).trans ((subset_insert a _).trans h₁))
  refine ⟨_,p.replace ha ht h₄ h₃ h₅,?_⟩
  rw [Function.update_self,insert_comm]
  exact h₁

theorem Segment.swap (s : Segment G t K i b S)
    (p : Completion G t K P) (hs : insert b S ⊆ P i)
    (ha : Free P a) (hr : G.ok i (insert a S))
    (hc : S.card + 1 = t i) : ∃ Q, Completion G t K Q ∧ Free Q b := by
  have hb : b ∈ P i := hs (mem_insert_self _ _)
  have he : S ⊆ P i := (subset_insert _ _).trans hs
  have ho : a ∉ S := fun ha' => ha i (he ha')
  have hn : b ≠ a := fun e => ha i (e ▸ hb)
  refine ⟨_,p.replace ha hr ?_ ?_ (s.sub.trans (subset_insert _ _)),
    p.toPack.release hb (by simp [hn,s.missing])⟩
  · exact insert_subset (mem_insert_self _ _) (he.trans (subset_insert _ _))
  · rwa [card_insert_of_notMem ho]

end

end Mettapedia.Combinatorics.WitnessRigidity.RootPacking
