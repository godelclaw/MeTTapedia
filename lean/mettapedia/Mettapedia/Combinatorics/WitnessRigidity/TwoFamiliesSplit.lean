import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesFreeze

/-!
# A joint binomial bound for frozen terms and remaining positive traces
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open PairGround PersistentProbe

variable {c q l v : ℕ}

variable {W R' T' : Finset (Finset I)}

theorem split_exists (hw : ∀ B ∈ W, B.card = b) (ha : ∀ E ∈ G, E.card ≤ a)
    (hc : ∀ B ∈ W, DNF G B) :
    ∃ H R C n, Split G W a b H R C n := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases hh : Heavy G W
    · obtain ⟨E,he,X,hx,Y,hy,hn,hd,hd'⟩ := hh
      have hs : afterTerm W E ⊂ W :=
        ⟨filter_subset _ _,fun h => (mem_filter.mp (h hx)).2 hd⟩
      obtain ⟨H,R,C,n,h⟩ := ih _ hs
        (fun _ hz => hw _ (hs.1 hz)) (fun _ hz => hc _ (hs.1 hz))
      refine ⟨insert E H,R,C,n+2,
        ⟨insert_subset he h.frozen,h.remaining.trans hs.1,h.sub,h.pairs,?_,
          two_fresh hw hx hy hn (ha _ he) hd hd' h.listed,?_⟩⟩
      · intro B hb
        by_cases hh : Disjoint E B
        · exact .inl ⟨_,mem_insert_self ..,hh⟩
        rcases h.covers B (mem_filter.mpr ⟨hb,hh⟩) with ⟨T,ht,hd⟩|hr
        · exact .inl ⟨_,mem_insert_of_mem ht,hd⟩
        exact .inr hr
      have := card_insert_le E H
      have := h.bill
      omega
    obtain ⟨C,h,hs⟩ := light hw ha hc hh
    exact ⟨∅,W,C,W.card,
      ⟨empty_subset _,Subset.refl _,hs,h,fun _ hb => .inr hb,list_rows h,by simp⟩⟩

theorem Split.cost (h : Split G W a b H R' C n) (hw : ∀ B ∈ W, B.card = b) :
    2*H.card + R'.card ≤ (b+a+1).choose b := by
  rw [add_assoc b a 1]
  exact h.bill.trans (h.listed.bound fun _ hb => (hw _ hb).le)

def topTests (G : Finset (Finset I)) (U : Finset I) (b : ℕ) :=
  (U.powersetCard b).filter (DNF G)

theorem topTests_size (hx : X ∈ topTests G U b) : X.card = b :=
  (mem_powersetCard.mp (mem_filter.mp hx).1).2

theorem Split.accept (h : Split G (topTests G U b) a b H R' C n)
    (ht : Serves R' C b v (a+c) T') (hx : X ∈ topTests G U b) :
    DNF (H ∪ T') X := by
  rcases h.covers _ hx with ⟨E,he,hd⟩|hr
  · exact ⟨_,mem_union_left _ he,hd⟩
  obtain ⟨E,he,hd⟩ := ht.trace h.pairs hr
  exact ⟨_,mem_union_right _ he,hd⟩

theorem Split.valid (h : Split G W a b H R' C n)
    (ht : Serves R' C b v (a+c) T') (hb : B.card ≤ b)
    (hx : DNF (H ∪ T') B) : DNF G B := by
  obtain ⟨E,he,hd⟩ := hx
  rcases mem_union.mp he with he|he
  · exact ⟨_,h.frozen he,hd⟩
  obtain ⟨E,hE,hE'⟩ := ht.sound _ hb ⟨_,he,hd⟩
  exact ⟨_,h.sub hE,hE'⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
