import Mettapedia.Combinatorics.WitnessRigidity.CrossReadStar

/-!
# Crossed histories can be spliced when they agree on the skipped coordinates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CrossRead
open Finset CrossMass
open scoped Classical

variable {I A B : Type*}

noncomputable section

def Separate (L : Reader I A) (R : Reader I B) (E : A → B → Prop) :=
  ∀ ⦃a b⦄, E a b → Disjoint (L.reads a) (R.reads b)

def SameGap (L : Reader I A) (R : Reader I B) (a : A) (b : B) (y z : Bits I) :=
  ∀ k, k ∉ L.reads a → k ∉ R.reads b → y k = z k

variable {x y z : Bits I} {L : Reader I A} {R : Reader I B} {a : A} {b : B}
    {E : A → B → Prop} {edge : I → I → Prop} {i j k : I}
variable {p : Bits I → A} {s : Bits I → B} {w : Bits I → ℝ}

theorem Together.glue (hy : Fits L a y) (hz : Fits R b z)
    (h : ∀ i ∈ L.reads a, i ∈ R.reads b → y i = z i) : Together L R a b := by
  let x (i : I) := if i ∈ L.reads a then y i else z i
  refine ⟨x,fun i hi => ?_,fun i hi => ?_⟩
  · simpa only [x,hi,ite_true] using hy i hi
  · unfold x
    split
    · next hj => exact (h i hj hi).trans (hz i hi)
    · exact hz i hi

theorem Separate.mix (hs : Separate L R E)
    (hy : Cross E p s x y) (hz : Cross E p s x z)
    (h₁ : Paired L R p s y) (h₂ : Paired L R p s z)
    (he : SameGap L R (p x) (s x) y z) : Together L R (p y) (s z) := by
  refine Together.glue h₁.1 h₂.2 (fun i hl hr => he i ?_ ?_)
  · exact fun ho => disjoint_left.mp (hs hz.1) ho hr
  · exact fun ho => disjoint_left.mp (hs hy.2) hl ho

theorem Sound.mixed (h : Sound edge L R E) (hs : Separate L R E)
    (hy : Cross E p s x y) (hz : Cross E p s x z)
    (h₁ : Paired L R p s y) (h₂ : Paired L R p s z)
    (he : SameGap L R (p x) (s x) y z)
    (hl : i ∈ L.reads (p x)) (hr : j ∈ R.reads (s x))
    (hij : edge i j) (hi : y i = true) : z j ≠ true := by
  intro hj
  obtain ⟨u,hu,hv⟩ := hs.mix hy hz h₁ h₂ he
  have ha := hu.turn (h₁.1.not_blocked hi)
    (show ¬ Blocks L (p y) j from fun hh => disjoint_left.mp (hs hy.2) hh.1 hr)
  have hb := hv.turn
    (show ¬ Blocks R (s z) i from fun hh => disjoint_left.mp (hs hz.1) hl hh.1)
    (h₂.2.not_blocked hj)
  exact h.legal ⟨_,hy.2⟩ ⟨_,hz.1⟩ ha hb hij (by simp [turnOn]) (by simp [turnOn])

end

end Mettapedia.Combinatorics.WitnessRigidity.CrossRead
