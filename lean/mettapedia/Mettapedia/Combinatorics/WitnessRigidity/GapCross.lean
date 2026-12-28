import Mettapedia.Combinatorics.WitnessRigidity.CrossReadEdges
import Mettapedia.Combinatorics.WitnessRigidity.GapCompletion

/-!
# Crossing two partial histories with a bounded number of conflicts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RereadGap
open Finset CrossRead CrossMass
open scoped Classical

noncomputable section

variable {I A B J : Type*}
variable {L : Reader I A} {R : Reader I B} {E : A → B → Prop} {edge : I → I → Prop}
variable {p : Bits I → A} {s : Bits I → B} {w m : Bits I → ℝ}
variable {x y z : Bits I} {a : A} {b : B} {g : ℕ}
variable [Fintype I] [Fintype J] {u v c : J → I}

theorem Safe.stars (h : Safe edge g L R E) (hx : Cross E p s x y)
    (hy : Paired L R p s y) (hc : Function.Injective c)
    (hs : ∀ j, SkippedStar edge L R (p x) (s x) (u j) (v j) (c j)) :
    count u v y ≤ (Overlaps L R (p y) (s y)).card + 2*g := by
  let T := univ.filter (Hits u v y)
  let A := univ.filter (fun j => Hits u v y j ∧ ¬ Blocks L (p y) (c j))
  let B := univ.filter (fun j => Hits u v y j ∧ ¬ Blocks R (s y) (c j))
  have ha : A.card ≤ g := by
    refine le_trans ?_ (h.member hx.2)
    apply card_le_card_of_injOn (fun j => (u j,c j)) _
      (show Function.Injective (fun j => (u j,c j)) from
        fun _ _ he => hc (Prod.mk.inj he).2).injOn
    intro j hj
    obtain ⟨hit,hb⟩ := (mem_filter.mp hj).2
    exact conflict.mpr ⟨(hs j).left,
      decide_eq_true ⟨hy.1.not_blocked hit.1,fun h => (hs j).first h.1⟩,
      decide_eq_true ⟨hb,fun h => (hs j).unseenR h.1⟩⟩
  have hb : B.card ≤ g := by
    refine le_trans ?_ (h.member hx.1)
    apply card_le_card_of_injOn (fun j => (v j,c j)) _
      (show Function.Injective (fun j => (v j,c j)) from
        fun _ _ he => hc (Prod.mk.inj he).2).injOn
    intro j hj
    obtain ⟨hit,hn⟩ := (mem_filter.mp hj).2
    exact conflict.mpr ⟨(hs j).right,
      decide_eq_true ⟨fun h => (hs j).second h.1,hy.2.not_blocked hit.2⟩,
      decide_eq_true ⟨fun h => (hs j).unseenL h.1,hn⟩⟩
  have hh : (T \ (A ∪ B)).card ≤ (Overlaps L R (p y) (s y)).card := by
    apply card_le_card_of_injOn c _ hc.injOn
    intro j hj
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hj
    have hu := (mem_filter.mp ht).2
    simpa [A,B,Overlaps,hu] using hn
  have hk := card_union_le A B
  have hd := le_card_sdiff (A ∪ B) T
  change T.card ≤ _
  omega

def opposition (u v : J → I) (y z : Bits I) :=
  univ.filter fun j => y (u j) = true ∧ z (v j) = true

theorem Safe.matching (h : Safe edge g L R E) (hs : Separate L R E)
    (hy : Cross E p s x y) (hz : Cross E p s x z)
    (h₁ : Paired L R p s y) (h₂ : Paired L R p s z)
    (he : SameGap L R (p x) (s x) y z)
    (hm : Matching edge L R (p x) (s x) u v) :
    (opposition u v y z).card ≤ g := by
  refine le_trans ?_ (h.maximal ⟨_,hy.2⟩ ⟨_,hz.1⟩ (hs.mix hy hz h₁ h₂ he))
  apply card_le_card_of_injOn (fun j => (u j,v j)) _
      (show Function.Injective (fun j => (u j,v j)) from
        fun _ _ h => hm.separate.1 (Prod.mk.inj h).1).injOn
  intro j hj
  obtain ⟨hl,hr⟩ := (mem_filter.mp hj).2
  exact conflict.mpr ⟨hm.arcs j,
    decide_eq_true ⟨h₁.1.not_blocked hl,fun hh => disjoint_left.mp (hs hz.1) (hm.left j) hh.1⟩,
    decide_eq_true ⟨fun hh => disjoint_left.mp (hs hy.2) hh.1 (hm.right j),h₂.2.not_blocked hr⟩⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.RereadGap
