import Mettapedia.Combinatorics.WitnessRigidity.WitnessCutExchange

/-!
# Mass and information bounds for arbitrary sufficient observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
open Finset CrossRead ProbeProjection Isolation SkipLaw SkipEdge SkipTrace SkipSparse SkipLoad PrefixFormula PrefixFormula.Form ProbeProjection.Rows FiniteCoupling RereadGap
open scoped Classical

noncomputable section

variable {I Y K : Type*} {U B Z : Finset I} {x z : Bits I} {a b : Scheme Y I}
variable {r t s n : ℕ}

variable {p q : Panel I Y} {y : Finset I → Bits I} {w : Bits Y}

variable {J M N C L : Type*} [Fintype I] [Fintype J] [Fintype L]
variable {G : I → I → Prop} {side : I → Bool} {paint : I × I → C}
variable {R : Bits I → Y → Prop} {F : K → Finset Y} {S : Finset Y}
variable {m : Messages R J M N s}


abbrev Ticket (F : K → Finset Y) (M N : Type*) := Σ k, M × (↥(F k) → N)

def Messages.issue (m : Messages R J M N s) (F : K → Finset Y)
    (k : K) (x : Bits I) : Ticket F M N :=
  ⟨k,m.common x,fun w => m.localMsg x w.val⟩

def Messages.valid (m : Messages R J M N s) (G : I → I → Prop)
    (F : K → Finset Y) (q : Ticket F M N) (x : Bits I) :=
  Sufficient R (Allowed G) (F q.1) x ∧ m.common x = q.2.1 ∧
  ∀ w : ↥(F q.1), m.localMsg x w.val = q.2.2 w

omit [Fintype J] in
theorem Messages.issued {k : K} (h : Sufficient R (Allowed G) (F k) x) :
    m.valid G F (m.issue F k x) x := ⟨h,rfl,fun _ => rfl⟩

omit [Fintype J] in
theorem Messages.stable (m : Messages R J M N s) (G : I → I → Prop)
    (F : K → Finset Y) (q : Ticket F M N) :
    Stable G s (m.valid G F q) m.owner := by
  refine ⟨m.small,?_⟩
  intro u _ hu
  apply (hu m.base).1
  intro w hw
  exact m.exchange u w (fun j k => (hu j).2.1.trans (hu k).2.1.symm)
    (fun j k => ((hu j).2.2 ⟨w,hw⟩).trans ((hu k).2.2 ⟨w,hw⟩).symm)

theorem Messages.mass (m : Messages R J M N s)
    (hg : Balanced G side paint s) (hl : expense*n < Fintype.card I)
    (book : L → Ticket F M N) :
    2^n * (seeds G side (fun x => ∃ l, m.valid G F (book l) x)).card ≤
    Fintype.card L * Fintype.card (Word I) :=
  FiniteCoupling.union_bound hg hl (fun l => ⟨m.owner,m.stable G F (book l)⟩)

theorem Messages.library (m : Messages R J M N s)
    (hg : Balanced G side paint s) (book : L → Ticket F M N)
    (hc : ∀ x, Legal G x → ∃ l, m.valid G F (book l) x)
    (hl : Fintype.card L ≤ 2^n) : Fintype.card I ≤ expense*n :=
  FiniteCoupling.cover hg hc (fun l => ⟨m.owner,m.stable G F (book l)⟩) hl

theorem Messages.budget [Fintype K] [Fintype M] [Fintype N] (m : Messages R J M N s)
    (hg : Balanced G side paint s)
    (hc : ∀ x, Legal G x → ∃ k, Sufficient R (Allowed G) (F k) x)
    (hl : Fintype.card M * ∑ k, Fintype.card N ^ (F k).card ≤ 2^n) :
    Fintype.card I ≤ expense*n := by
  apply m.library (F := F) hg id
  · intro x hx
    obtain ⟨k,hk⟩ := hc x hx
    exact ⟨m.issue F k x,Messages.issued hk⟩
  simpa [Ticket,Fintype.card_sigma,mul_sum] using hl

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
