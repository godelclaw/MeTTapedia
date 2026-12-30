import Mettapedia.Combinatorics.WitnessRigidity.WitnessCutLaw

/-!
# Which successful isolating indices can be selected from witness answers alone
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
open Finset CrossRead ProbeProjection Isolation SkipLaw SkipEdge SkipTrace SkipSparse SkipLoad PrefixFormula PrefixFormula.Form ProbeProjection.Rows FiniteCoupling RereadGap
open scoped Classical

noncomputable section

variable {I Y K : Type*} {U B Z : Finset I} {x z : Bits I} {a b : Scheme Y I}
variable {r t s n : ℕ}

variable {p q : Panel I Y} {y : Finset I → Bits I} {w : Bits Y}

variable {C : Type*} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {paint : I × I → C} {R : Bits I → Bits Y → Prop}
variable {F : K → Finset (Bits Y)} {d : Bits Y} {yes : K → Prop} {k : K}


variable {S T : Finset (Bits Y)} {l h m : ℕ} {A : Bits I → Prop}

variable {D : ℕ} {u : QueryTree (Bits Y) Bool Bool D}

open Eluder

theorem decode {Q O : Type*} [DecidableEq Q] (f : O → Prop) (t : QueryTree Q Bool O D) :
    ∃ v : QueryTree Q Bool Bool D, ∀ x, v.trace x = t.trace x ∧
      (v.run x = true ↔ f (t.run x)) := by
  induction t with
  | done b => exact ⟨.done (decide (f b)),fun x => ⟨rfl,by simp [QueryTree.run]⟩⟩
  | ask i t ih =>
    choose v hv using ih
    refine ⟨.ask i v,fun x => ?_⟩
    simp only [QueryTree.trace,QueryTree.run,(hv (x i) x).1,(hv (x i) x).2,true_and]

variable {O : Type*} {v : QueryTree (Bits Y) Bool O D}

theorem decode_event
    (ho : ∀ x z, Legal G x → A x → ¬Allowed G z →
      v.run (answers R x) ≠ v.run (answers R z))
    (hc : ∀ x, Legal G x → A x → Eluder.cost (Legal G) (Allowed G) R
      (cuts a s) (v.trace (answers R x)) ≤ l) :
    ∃ u : QueryTree (Bits Y) Bool Bool D,
      (∀ z, u.run (answers R z) = true → Allowed G z) ∧
      (∀ x, Legal G x → A x → u.run (answers R x) = true) ∧
      (∀ x, Legal G x → A x → Eluder.cost (Legal G) (Allowed G) R
        (cuts a s) (u.trace (answers R x)) ≤ l) := by
  obtain ⟨u,hu⟩ := decode (fun o => ∃ x, Legal G x ∧ A x ∧ v.run (answers R x) = o) v
  refine ⟨u,?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,ha,he⟩ := (hu _).2.mp hz
    by_contra hn
    exact ho x z hx ha hn he
  · exact fun x hx ha => (hu _).2.mpr ⟨x,hx,ha,rfl⟩
  · intro x hx ha
    rw [(hu _).1]
    exact hc x hx ha

/-- The output may be an explicit failure, and there is no condition on
gray inputs. Every forbidden input must avoid positive labels. -/
theorem oracle_mass (hg : Balanced G side paint s) (hs : 0 < s)
    (ht : Tracks R a ∅) (hn : Narrow r a ∅) (hl : expense*n < Fintype.card I)
    (ho : ∀ x z, Legal G x → A x → ¬Allowed G z →
      v.run (answers R x) ≠ v.run (answers R z))
    (hc : ∀ x, Legal G x → A x → Eluder.cost (Legal G) (Allowed G) R
      (cuts a s) (v.trace (answers R x)) ≤ l) :
    2^n * (seeds G side A).card ≤
      2^(sharedBits a s r + l) * Fintype.card (Word I) := by
  obtain ⟨_,hu,hv,he⟩ := decode_event ho hc
  exact adaptive_mass hg hs ht hn hl hu hv he

/-- An arbitrary list and an oracle controller. We only need correctness
on the forbidden side. Fresh reads, duplicates and forced probes can all
be charged via the same disagreement dimension. -/
theorem selection_mass (v : QueryTree (Bits Y) Bool K D)
    (hg : Balanced G side paint s) (hs : 0 < s)
    (ht : Tracks R a ∅) (hn : Narrow r a ∅) (hl : expense*n < Fintype.card I)
    (hd : Separates (fun x => Success (R x) F) yes (Legal G) (Allowed G))
    (hv : ∀ z, ¬Allowed G z → Success (R z) F (v.run (answers R z))) :
    2^n * (seeds G side (fun x => Success (R x) F (v.run (answers R x)) ∧
        Eluder.rank (differences (Legal G) (Allowed G) R) (v.trace (answers R x)) ≤ m)).card ≤
      2^(sharedBits a s r + (cuts a s * m + (m-1))) * Fintype.card (Word I) := by
  refine oracle_mass (v := v) hg hs ht hn hl ?_ (fun _ _ hx => Eluder.cost_bound hx.2)
  intro x z hx ha hz he
  have hh := (hd _ _ ha.1).1 hx
  rw [he] at hh
  exact hz ((hd z _ (hv z hz)).2 hh)

theorem Affordable.of_tree {Y : Type} {a : Scheme Y I} {R : Bits I → Bits Y → Prop}
    {v : QueryTree (Bits Y) Bool O D}
    (ht : Tracks R a ∅) (hn : Narrow r a ∅)
    (ho : ∀ x z, Legal G x → A x → ¬Allowed G z →
      v.run (answers R x) ≠ v.run (answers R z))
    (hc : ∀ x, Legal G x → A x → Eluder.cost (Legal G) (Allowed G) R
      (cuts a s) (v.trace (answers R x)) ≤ l)
    (hb : sharedBits a s r + l ≤ m) : Affordable G s m A := by
  obtain ⟨u,hu,hv,he⟩ := decode_event ho hc
  exact ⟨Y,a,r,D,R,u,l,ht,hn,hu,hv,he,hb⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
