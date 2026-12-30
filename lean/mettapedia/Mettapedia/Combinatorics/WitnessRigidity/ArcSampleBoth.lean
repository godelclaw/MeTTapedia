import Mettapedia.Combinatorics.WitnessRigidity.ArcSampleFormula
import Mettapedia.Combinatorics.WitnessRigidity.ArcSampleAccess
import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingCover
import Mettapedia.Combinatorics.WitnessRigidity.ArcSampleCover

/-!
# Simultaneous deterministic and randomized bounds for a fixed list
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArcSample
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation PrefixFormula PrefixFormula.Form ProbeProjection ProbeProjection.Rows WitnessCut SkipTrace SkipLoad
open scoped Classical

noncomputable section

variable {I K : Type*} [Fintype I] {G : I → I → Prop} {x y : Bits I}
variable {F : K → Finset (Bits I)} {m n : ℕ}


variable {J : Type*} {p : Wiring I J} {R : Bits J → Bits I → Prop}
variable {U : Finset I} {s : ℕ} {side : I → Bool}


variable {Z : Type*} [Fintype Z] {C : Type*} {paint : I × I → C}

def ExactAt [DecidableEq J] (p : Wiring I J) (R : Bits J → Bits I → Prop)
    (G : I → I → Prop) (F : K → Finset (Bits I)) (n : ℕ) :=
  ∃ (d : ℕ) (t : QueryTree J Bool (Index G K) d),
    (∀ y, Success (R (p.bit y)) (columns G F) (t.run (p.bit y))) ∧
    (t.trace (p.bit blank)).card ≤ n

/-- All input words in the wired family are satisfiable. The list
itself must be valid on the entire physical language. -/
structure Comparison [DecidableEq J] (p : Wiring I J) (R : Bits J → Bits I → Prop)
    (G : I → I → Prop) (F : K → Finset (Bits I)) [Fintype J] : Prop where
  valid : Valid R (columns G F)
  separate : p.Separate univ
  blank : ∀ x, R (p.bit x) ArcSample.blank
  eval : ∀ x y, R (p.bit x) y ↔ solution G x y
  samples : 0 < Fintype.card (Draws G 150)
  random : ∃ f : Draws G 150 → Bits I → Index G K, (∀ w, p.Batch (f w) 300) ∧
    ∀ x, 3 * (univ.filter fun w => ¬Success (R (p.bit x)) (columns G F) (f w x)).card ≤
      Fintype.card (Draws G 150)
  exactCost : ∀ n, ExactAt p R G F n ↔ ∃ U : Finset I, U.card ≤ n ∧ Covers G U
  lower : ∀ n, ExactAt p R G F n → 393 * Fintype.card I ≤ 800*n
  upper : ExactAt p R G F (Fintype.card I/2 - 3*Fintype.card I/800)

theorem compare [Fintype J] [DecidableEq J] [Nonempty I]
    (hg : Balanced G side paint s) (hv : Valid R (columns G F))
    (hp : p.Separate univ) (h : ∀ x y, R (p.bit x) y ↔ solution G x y) :
    Comparison p R G F := by
  have hd : 99 * Fintype.card I ≤ (arcs G).card := by have := hg.dense;omega
  have ha := arc_limit hg.degree
  refine ⟨hv,hp,fun x => (h x _).mpr (satisfies _ _),h,?_,?_,
    fun _ => cover_iff h hv,?_,?_⟩
  · rw [draws_card]
    exact pow_pos ((by have := Fintype.card_pos (α := I); omega : 0 < (arcs G).card)) _
  · refine ⟨fun w x => output K x (scan w),fun w => sampled h K w,?_⟩
    intro x
    have hh (j) : Success (R (p.bit x)) (columns G F) j ↔
        Success (solution G x) (columns G F) j := success_congr fun y _ => h x y
    simpa only [hh,mistakes] using bounded ha F x
  · intro n hn
    obtain ⟨U,hu,hc⟩ := (cover_iff h hv).mp hn
    have := hc.lower hg.toSparse
    omega
  · obtain ⟨U,hu,he⟩ := upper hg.toSparse hg.across hg.sides
    exact (cover_iff h hv).mpr ⟨_,he.le,hu⟩

abbrev Aux (I Z : Type*) [Fintype I] [Fintype Z] (n : ℕ) :=
  Menu (Fintype.card I) (n * (Fintype.card Z + 1))

theorem physical [DecidableEq Z] [Nonempty I] (hg : Balanced G side paint s)
    (e : Tag I ↪ Bits Z) (hb : slots G ≤ n) :
    ∃ (F : Aux I Z n → Finset (Bits I)) (a : Scheme I I)
      (p : Wiring I (Address n Z)), a.size ≤ n ∧ a.uses = univ.toList ∧
      Tracks (solution G) a ∅ ∧ Narrow 0 a ∅ ∧ (∀ x, dom e n (p.bit x)) ∧
      Comparison p (sat e n) G F := by
  have he : Fintype.card (Bits (Address n Z)) ≤ 2^(n*(Fintype.card Z+1)) := by
    simp [Bits,Address,Fintype.card_option]
  obtain ⟨F,hF⟩ := supply G (sat e n) he
  obtain ⟨a,p,ha,hu,ht,hn,hp,hh⟩ := separated e hb
  exact ⟨F,a,p,ha,hu,ht,hn,fun x => (hh x).1,compare hg hF hp (fun x => (hh x).2.2)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArcSample
