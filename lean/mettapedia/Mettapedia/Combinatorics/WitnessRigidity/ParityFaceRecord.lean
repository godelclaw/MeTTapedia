import Mettapedia.Combinatorics.WitnessRigidity.ParityFaceAnswers

/-!
# What information is left in records of omitted positions?
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ParityFace
open Finset LocalCertificate.Cylinder
open scoped Classical
variable {I : Type*} {p f : (I → Bool) → Bool}
variable [Fintype I] [DecidableEq I] {d : ℕ}
variable {Q : (I → Bool) → Finset I} {s : Finset I} {k : ℕ}

/-- A record gives the omitted positions. The inspected bits recover
both the record itself and the verdict. -/
def Record (f : (I → Bool) → Bool) (Q : (I → Bool) → Finset I) : Prop :=
  ∀ x y, (∀ i ∉ Q x, x i = y i) → Q x = Q y ∧ f x = f y

def omitted {O : Type*} (t : QueryTree I Bool O k) (x : I → Bool) := (t.trace x)ᶜ

omit [Fintype I] [DecidableEq I] in
theorem Record.face (h : Record f Q) (x : I → Bool) : Face f x (Q x) :=
  fun y hy => (h x y hy).2

omit [Fintype I] [DecidableEq I] in
theorem Record.stable (h : Record f Q) (x : I → Bool) {i : I} (hi : i ∈ Q x) :
    Q x = Q (flip i x) ∧ Safe f x i :=
  h _ _ (fun j hj => (flip_away (show j ≠ i from fun e => hj (e.symm ▸ hi)) x).symm)

theorem record_of_tree {O : Type*} {R : (I → Bool) → O → Prop}
    (h : Transfers R (Value f)) {t : QueryTree I Bool O k} (ht : Solves R t) :
    Record f (omitted t) := by
  intro x y he
  have hh (i : I) (hi : i ∈ t.trace x) : x i = y i := he i (by simp [omitted,hi])
  have ha : Ready R x (t.trace x) := ⟨t.run x,fun z hz => by
    rw [t.indistinguishable hz]; exact ht z⟩
  obtain ⟨b,hb⟩ := h x _ ha
  exact ⟨congrArg (·ᶜ) (LocalCertificate.trace_eq t hh),
    (hb x (by simp)).trans (hb y hh).symm⟩

omit [DecidableEq I] in
theorem Record.bound (hp : Alternates p) (h : Extremal p f d) (hc : Faced f d)
    (hq : Record f Q) (x : I → Bool) : (Q x).card ≤ d := by
  obtain ⟨t,ht,he⟩ := extend hp h hc (hq.face x)
  exact (card_le_card ht).trans_eq he.1

end Mettapedia.Combinatorics.WitnessRigidity.ParityFace
