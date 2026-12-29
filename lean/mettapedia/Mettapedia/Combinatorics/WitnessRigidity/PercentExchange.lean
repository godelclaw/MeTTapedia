import Mettapedia.Combinatorics.WitnessRigidity.PercentPin

/-!
# Why a shared read on an empty edge does not interfere with a reversal
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass RereadGap
open scoped Classical

noncomputable section

variable {I A B J : Type*}
variable {L : Reader I A} {R : Reader I B} {E : A → B → Prop} {edge : I → I → Prop}
variable {p : Bits I → A} {s : Bits I → B} {w m : Bits I → ℝ}
variable {x y z : Bits I} {a : A} {b : B}
variable {u v : J → I} {r : ℕ} {t : ℝ}

/-- A tested edge may be read from the opposite block only when empty. -/
def Aligned (L : Reader I A) (R : Reader I B) (a : A) (b : B)
    (u v : J → I) (y : Bits I) :=
  ∀ j, v j ∈ L.reads a ∨ u j ∈ R.reads b → y (u j) = false ∧ y (v j) = false

variable [Fintype J] {out : Bits I}

theorem mix {d : B} (hy : Fits L a y) (hz : Fits R d z)
    (ly : ∀ j, v j ∈ L.reads a → y (u j) = false ∧ y (v j) = false)
    (rz : ∀ j, u j ∈ R.reads d → z (u j) = false ∧ z (v j) = false)
    (oy : Oriented u v univ y out) (oz : Oriented u v univ z out) : Together L R a d := by
  apply Together.glue hy hz
  intro i hi hj
  by_cases hw : ∃ j, i = u j ∨ i = v j
  · obtain ⟨j,rfl|rfl⟩ := hw
    · obtain ⟨h₁,h₂⟩ := rz j hj
      have hh := same_pair oy oz j
      simp [h₁,h₂] at hh
      exact hh.1.trans h₁.symm
    · obtain ⟨h₁,h₂⟩ := ly j hi
      have hh := same_pair oz oy j
      simp [h₁,h₂] at hh
      exact h₂.trans hh.2.symm
  · push Not at hw
    exact (oy.2 i (fun j _ => hw j)).symm.trans (oz.2 i (fun j _ => hw j))

/-- The selected word need not itself have positive weight. Its two
transcripts must be individually represented by used histories. -/
structure Clean (L : Reader I A) (R : Reader I B) (E : A → B → Prop)
    (p : Bits I → A) (s : Bits I → B) (u v : J → I) (y : Bits I) : Prop where
  left : ∃ d, E (p y) d
  right : ∃ c, E c (s y)
  pair : Paired L R p s y
  aligned : Aligned L R (p y) (s y) u v y

theorem Clean.excludes (h : Sound edge L R E) (he : ∀ j, edge (u j) (v j))
    (hy : Clean L R E p s u v y) (hz : Clean L R E p s u v z)
    (oy : Oriented u v univ y out) (oz : Oriented u v univ z out)
    (j : J) (hi : y (u j) = true) (hj : z (v j) = true) : False := by
  obtain ⟨_,ha,hb⟩ := mix hy.pair.1 hz.pair.2
    (fun k hk => hy.aligned k (.inl hk)) (fun k hk => hz.aligned k (.inr hk)) oy oz
  exact h.legal hy.left hz.right
    (ha.turn (hy.pair.1.not_blocked hi)
      (fun hh => Bool.false_ne_true ((hy.aligned j (.inl hh.1)).1.symm.trans hi)))
    (hb.turn (fun hh => Bool.false_ne_true ((hz.aligned j (.inr hh.1)).2.symm.trans hj))
      (hz.pair.2.not_blocked hj))
    (he j) (by simp [turnOn]) (by simp [turnOn])

theorem Clean.unique (h : Sound edge L R E) (he : ∀ j, edge (u j) (v j))
    (hy : Clean L R E p s u v y) (hz : Clean L R E p s u v z)
    (oy : Oriented u v univ y out) (oz : Oriented u v univ z out) : y = z := by
  have hh (j : J) : y (u j) = z (u j) ∧ y (v j) = z (v j) := by
    have hu := same_pair oy oz j
    have hf := hy.excludes h he hz oy oz j
    have hg := hz.excludes h he hy oz oy j
    cases h₁ : y (u j) <;> cases h₂ : y (v j) <;>
      cases h₃ : z (u j) <;> cases h₄ : z (v j) <;>
      simp_all only [Bool.or_true,Bool.or_false,
        Bool.false_eq_true,Bool.true_eq_false,true_implies,and_self]
  funext i
  by_cases hw : ∃ j, i = u j ∨ i = v j
  · obtain ⟨j,rfl|rfl⟩ := hw
    · exact (hh j).1
    · exact (hh j).2
  · push Not at hw
    exact (oy.2 i (fun j _ => hw j)).symm.trans (oz.2 i (fun j _ => hw j))

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
