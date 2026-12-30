import Mettapedia.Combinatorics.WitnessRigidity.PrefixGuards
import Mettapedia.Combinatorics.WitnessRigidity.WitnessCutCopies
import Mettapedia.Combinatorics.WitnessRigidity.ArcSampleColumns

/-!
# A linear-size ordinary formula with separated source variables
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArcSample
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation PrefixFormula PrefixFormula.Form ProbeProjection ProbeProjection.Rows WitnessCut
open scoped Classical

noncomputable section

variable {I K : Type*} [Fintype I] {G : I → I → Prop} {x y : Bits I}
variable {F : K → Finset (Bits I)} {m n : ℕ}


def slots (G : I → I → Prop) := 5 + Fintype.card I * 8 + (arcs G).card * 4

theorem bad_test (G : I → I → Prop) :
    Test (1 + (arcs G).card*4) (fun y => ¬Legal G y) := by
  let P (a : I × I) (y : Bits I) := y a.1 = true ∧ y a.2 = true
  have he (a) (_ : a ∈ arcs G) : Test 3 (P a) :=
    ⟨meet (atom a.1) (atom a.2),by simp [size],by simp [P,eval]⟩
  obtain ⟨f,hf,hs⟩ := any_test (arcs G) he
  refine ⟨f,hf,?_⟩
  intro y
  rw [hs]
  constructor
  · rintro ⟨⟨i,j⟩,h,hi,hj⟩ hy
    exact hy (mem_arcs.mp h) hi hj
  · intro hn
    by_contra he
    exact hn fun i j h hi hj => he ⟨(i,j),mem_arcs.mpr h,hi,hj⟩

theorem scheme (G : I → I → Prop) :
    ∃ a : Scheme I I, a.size ≤ slots G ∧ a.uses = univ.toList ∧
      ∀ x y, a.eval (value x) y = true ↔ solution G x y := by
  obtain ⟨b,hb,eb⟩ := bad_test G
  obtain ⟨g,hg,eg⟩ := equal_test (blank : Bits I)
  let a := join (fixed g) (meet (fixed b) (guards atom univ.toList))
  refine ⟨a,?_,by simp [a],?_⟩
  · have hh := guards_size (I := I) (Y := I) (T := atom) (n := 1)
      (fun i => by simp [size]) univ.toList
    rw [length_toList,card_univ] at hh
    simp only [slots,a,size,fixed_size]
    omega
  · intro x y
    simp [a,eval,eg,eb,guards_eval,solution,inside]

theorem separated {Z : Type*} [Fintype Z] (e : Tag I ↪ Bits Z) (hb : slots G ≤ n) :
    ∃ (a : Scheme I I) (p : Wiring I (Address n Z)),
      a.size ≤ n ∧ a.uses = univ.toList ∧ Tracks (solution G) a ∅ ∧ Narrow 0 a ∅ ∧
      p.Separate univ ∧ ∀ x, dom e n (p.bit x) ∧ sat e n (p.bit x) blank ∧
        ∀ y, sat e n (p.bit x) y ↔ solution G x y := by
  obtain ⟨a,ha,hu,he⟩ := scheme G
  have hn : a.uses.Nodup := by rw [hu];exact nodup_toList _
  obtain ⟨p,hp,h⟩ := wire e (ha.trans hb) hn
  refine ⟨a,p,ha.trans hb,hu,?_,linear_narrow hn,hp,?_⟩
  · intro x z _ y hh
    rw [← he,← he]
    exact iff_of_eq (congrArg (· = true) hh)
  · intro x
    have hh (y) := ((h x).2 y).trans (he x y)
    exact ⟨(h x).1,(hh _).mpr (satisfies _ _),hh⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArcSample
