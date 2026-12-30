import Mettapedia.Combinatorics.WitnessRigidity.LocalCertificateTree
import Mettapedia.Combinatorics.WitnessRigidity.ProbeProjectionBatch

/-!
# Exact per-input certificate complexity through a projection
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProbeProjection.Wiring
open Finset CrossRead LocalCertificate
open scoped Classical

noncomputable section

variable {I J O : Type*} {p : Wiring I J} {U : Finset I}
variable {R : Bits J → O → Prop} {x : Bits I} {n : ℕ}


def Certifies (p : Wiring I J) (R : Bits J → O → Prop) (x : Bits I) (U : Finset I) :=
  ∃ o, ∀ y, (∀ i ∈ U, x i = y i) → R (p.bit y) o

theorem recover_at (p : Wiring I J) (x y : Bits I) {i : I} (h : x i = y i) :
    p.recover (p.bit x) i = p.recover (p.bit y) i := by
  unfold recover
  split
  · next he => simp [bit,he.choose_spec,h]
  · rfl

theorem project (p : Wiring I J) (U : Finset I) :
    ∃ S : Finset J, S.card ≤ U.card ∧
      ∀ x y, (∀ j ∈ S, p.bit x j = p.bit y j) →
        ∃ z, p.bit z = p.bit y ∧ ∀ i ∈ U, x i = z i := by
  let f (z : Bits I) (i : ↥U) := p.recover (p.bit z) i.val
  have hp : p.Factors f := fun _ _ he => by simp [f,he]
  have hu : Local f U := fun x y he => funext (fun i => p.recover_at x y (he _ i.property))
  obtain ⟨S,hs,g,hg⟩ := hp.batch hu
  refine ⟨S,hs,?_⟩
  intro x y he
  have hf : f x = f y := by
    rw [← hg,← hg]
    exact congrArg g (funext fun j => he j.val j.property)
  let z (i : I) := if i ∈ U then x i else y i
  refine ⟨z,?_,fun i hi => (ite_eq_left hi).symm⟩
  have hh : p.recover (p.bit z) = p.recover (p.bit y) := by
    funext i
    by_cases hi : i ∈ U
    · exact (p.recover_at z x (ite_eq_left hi)).trans (congrFun hf ⟨i,hi⟩)
    exact p.recover_at z y (ite_eq_right hi)
  exact (p.recovered z).symm.trans ((congrArg p.bit hh).trans (p.recovered y))

variable [DecidableEq J]

theorem local_certificate {d : ℕ} (t : QueryTree J Bool O d)
    (ht : ∀ y, R (p.bit y) (t.run (p.bit y))) :
    Certifies p R x (p.support (t.trace (p.bit x))) := by
  refine ⟨t.run (p.bit x),?_⟩
  intro y he
  have hh : t.run (p.bit x) = t.run (p.bit y) := by
    apply t.indistinguishable
    intro j hj
    unfold bit
    cases h : p.tap j with
    | none => rfl
    | some i => simp only [he i ((p.mem_support _ _).mpr ⟨j,hj,h⟩)]
  rw [hh]
  exact ht _

omit [DecidableEq J] in
theorem support_le (p : Wiring I J) (S : Finset J) : (p.support S).card ≤ S.card :=
  (Nat.le_add_right _ _).trans ((p.account S).le.trans (card_filter_le _ _))

/-- The order on the distinguished input can be chosen first. On other
branches read the rest of the physical word if needed. -/
theorem Certifies.tree [Fintype J] (h : Certifies p R x U)
    (hv : ∀ y, ∃ o, R (p.bit y) o) :
    ∃ (d : ℕ) (t : QueryTree J Bool O d),
      (∀ y, R (p.bit y) (t.run (p.bit y))) ∧ (t.trace (p.bit x)).card ≤ U.card := by
  obtain ⟨o,ho⟩ := h
  obtain ⟨S,hs,hS⟩ := p.project U
  choose g hg using hv
  let z := p.bit x
  let L := (univ \ S).toList
  let next (w : Bits J) : QueryTree J Bool O (0+L.length) :=
    if w = z then .done o else batch w (fun v => .done (k := 0) (g (p.recover v))) L
  let t := batch z next S.toList
  refine ⟨_,t,?_,?_⟩
  · intro y
    obtain ⟨w,hw,ha,hr,_⟩ := batch_set z next S (p.bit y)
    change R (p.bit y) ((batch z next S.toList).run (p.bit y))
    rw [hr]
    unfold next
    split
    · next he =>
      obtain ⟨u,hu,hu'⟩ := hS x y (fun i hi => (congrFun he.symm i).trans (hw i hi))
      rw [← hu]
      exact ho _ hu'
    · obtain ⟨v,hv,ha',hr',_⟩ := batch_set w (fun v => .done (k := 0) (g (p.recover v)))
        (univ \ S) (p.bit y)
      have he : v = p.bit y := by
        funext i
        by_cases hi : i ∈ S
        · exact (ha' i (by simp [hi])).trans (hw i hi)
        exact hv i (by simp [hi])
      rw [hr',he,QueryTree.run]
      simpa only [recovered] using hg (p.recover (p.bit y))
  · obtain ⟨w,hw,ha,_,ht⟩ := batch_set z next S z
    have he : w = z := funext fun i => by
      by_cases hi : i ∈ S
      · exact hw _ hi
      exact ha _ hi
    change ((batch z next S.toList).trace z).card ≤ _
    simpa [ht,he,next,QueryTree.trace] using hs

theorem certificate_iff [Fintype J] (hv : ∀ y, ∃ o, R (p.bit y) o) :
    (∃ (d : ℕ) (t : QueryTree J Bool O d),
      (∀ y, R (p.bit y) (t.run (p.bit y))) ∧ (t.trace (p.bit x)).card ≤ n) ↔
    ∃ U : Finset I, U.card ≤ n ∧ Certifies p R x U := by
  constructor
  · rintro ⟨_,t,ht,hs⟩
    exact ⟨_,(p.support_le _).trans hs,local_certificate t ht⟩
  rintro ⟨_,hu,h⟩
  obtain ⟨_,t,ht,hs⟩ := h.tree hv
  exact ⟨_,t,ht,hs.trans hu⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ProbeProjection.Wiring
