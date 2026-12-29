import Mettapedia.Combinatorics.WitnessRigidity.GatePiecesCover

/-!
# A linear shared circuit for the two witness tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GatePieces
open Finset DynamicCover SkipLaw SkipTrace SkipLoad
open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I] {G : I → I → Prop}

/-- Two output gates, one literal gate per vertex and one AND per arc. -/
abbrev EdgeGates (G : I → I → Prop) := Bool ⊕ I ⊕ ↥(arcs G)

def edgeScope (G : I → I → Prop) : EdgeGates G → Finset I
  | .inl false => ∅
  | .inl true => univ
  | .inr (.inl i) => {i}
  | .inr (.inr p) => {p.val.1,p.val.2}

def edgeYes (G : I → I → Prop) : EdgeGates G → CrossRead.Bits I → Prop
  | .inl false => fun _ => True
  | .inl true => fun x => ¬ Legal G x
  | .inr (.inl i) => fun x => x i = true
  | .inr (.inr p) => fun x => x p.val.1 = true ∧ x p.val.2 = true

def edgeLevel (G : I → I → Prop) : EdgeGates G → ℕ
  | .inl false => 0
  | .inl true => 2
  | .inr (.inl _) => 0
  | .inr (.inr _) => 1

def edgeDAG (h : ∀ i, ¬ G i i) : DAG I (EdgeGates G) 1 where
  scope := edgeScope G
  yes := edgeYes G
  level := edgeLevel G
  rules := by
    rintro (b|i|p)
    · cases b
      · exact .leaf (by simp [edgeScope]) (fun _ _ _ _ => trivial)
      apply Rule.choice
      intro x hx
      by_contra hn
      apply hx
      intro i j hg hi hj
      let p : ↥(arcs G) := ⟨(i,j),mem_arcs.mpr hg⟩
      exact hn ⟨.inr (.inr p),by simp [edgeLevel],subset_univ _,⟨hi,hj⟩,
        fun z hz he => he hg hz.1 hz.2⟩
    · apply Rule.leaf (by simp [edgeScope])
      intro x z hh hx
      exact (hh i (by simp [edgeScope])).symm.trans hx
    · have hne : p.val.1 ≠ p.val.2 := by
        have hg := mem_arcs.mp p.property
        intro he
        rw [he] at hg
        exact h _ hg
      exact .both (.inr (.inl p.val.1)) (.inr (.inl p.val.2))
        (by simp [edgeLevel]) (by simp [edgeLevel]) (by simp [edgeScope,hne])
        (by simp [edgeScope]) (fun _ => Iff.rfl)

theorem edge_size (hd : ∀ i, (nb G i).card ≤ 100) :
    Fintype.card (EdgeGates G) ≤ 101 * Fintype.card I + 2 := by
  have hh := SkipSparse.cap hd univ univ
  simp [SkipSparse.countTo,SkipSparse.between] at hh
  simp only [EdgeGates,Fintype.card_sum,Fintype.card_coe,Fintype.card_bool]
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.GatePieces
