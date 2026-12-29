import MettapediaFourColor.LocalPortFiveChords

/-!
# The product law for repeated diagonals

Inequalities can be imposed by drawing one chord per earlier hole.
Equalities follow by subtracting counts. This extra step is useful
because identifying several pairs of vertices can create loops.
All restrictions are on the same set of complete fields.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {s t : Finset W} {z : W → Fin 5 → W} {x : W}
  {Z : Finset (W → Ink)} {P : (W → Ink) → Prop}

def avoiding (Z : Finset (W → Ink)) (z : W → Fin 5 → W) (t : Finset W) :=
  Z.filter fun p => ∀ x ∈ t, p (z x 0) ≠ p (z x 2)

theorem in_avoiding {p : W → Ink} (h : p ∈ avoiding Z z t) : p ∈ Z :=
  (Finset.mem_filter.mp h).1


def hit (Z : Finset (W → Ink)) (z : W → Fin 5 → W) (s : Finset W) :=
  Z.filter fun p => ∀ x ∈ s, p (z x 0) = p (z x 2)

theorem in_hit {p : W → Ink} (h : p ∈ hit Z z s) :
    p ∈ Z ∧ ∀ x ∈ s, p (z x 0) = p (z x 2) := Finset.mem_filter.mp h

def Law (Z : Finset (W → Ink)) (z : W → Fin 5 → W) (s : Finset W) :=
  ∀ t ⊆ s, ∀ x ∈ s, x ∉ t →
    5 * ((avoiding Z z t).filter fun p => p (z x 0) ≠ p (z x 2)).card =
      4 * (avoiding Z z t).card

private theorem next [DecidableEq W] (Z : Finset (W → Ink)) (z : W → Fin 5 → W)
    (x : W) (t : Finset W) : avoiding Z z (insert x t) =
      (avoiding Z z t).filter fun p => p (z x 0) ≠ p (z x 2) := by
  ext p
  simp only [avoiding, Finset.mem_filter, Finset.forall_mem_insert]
  tauto

private theorem split (Z : Finset (W → Ink)) (z : W → Fin 5 → W) (x : W) :
    (Z.filter fun p => p (z x 0) = p (z x 2)).card +
      (Z.filter fun p => p (z x 0) ≠ p (z x 2)).card = Z.card := by
  exact Finset.card_filter_add_card_filter_not _

theorem Law.condition [DecidableEq W] (h : Law Z z (insert x s)) (out : x ∉ s) :
    Law (Z.filter fun p => p (z x 0) = p (z x 2)) z s := by
  intro t sub y hy ne
  have a := h t (sub.trans (Finset.subset_insert _ _)) y (Finset.mem_insert_of_mem hy) ne
  have b := h (insert x t) (Finset.insert_subset_insert _ sub) y (Finset.mem_insert_of_mem hy)
    (by simp only [Finset.mem_insert]; exact fun e => e.elim (fun f => out (f ▸ hy)) ne)
  rw [next] at b
  have before := split (avoiding Z z t) z x
  have after := split ((avoiding Z z t).filter fun p => p (z y 0) ≠ p (z y 2)) z x
  rw [Finset.filter_comm, Finset.filter_comm (s := avoiding Z z t)
    (p := fun p => p (z y 0) ≠ p (z y 2)) (q := fun p => p (z x 0) ≠ p (z x 2))] at after
  have filt : avoiding (Z.filter fun p => p (z x 0) = p (z x 2)) z t =
      (avoiding Z z t).filter fun p => p (z x 0) = p (z x 2) := Finset.filter_comm _ _ _
  rw [filt]
  omega

theorem Law.product (h : Law Z z s) : 5 ^ s.card * (hit Z z s).card = Z.card := by
  classical
  induction s using Finset.induction_on generalizing Z with
  | empty => simp [hit]
  | @insert x s out ih =>
    have a := h ∅ (Finset.empty_subset _) x (Finset.mem_insert_self _ _) (Finset.notMem_empty _)
    have empty : avoiding Z z ∅ = Z := by simp [avoiding]
    rw [empty] at a
    have b := split Z z x
    have eq : hit Z z (insert x s) = hit (Z.filter fun p => p (z x 0) = p (z x 2)) z s := by
      ext p
      simp only [hit, Finset.mem_filter, Finset.forall_mem_insert, and_assoc]
    rw [eq,Finset.card_insert_of_notMem out,pow_succ',mul_assoc,ih (h.condition out)]
    omega

variable [Fintype W] [DecidableEq W] [G.LocallyFinite]

theorem Family.law (f : Family R s z) (d : Triple.Atlas R)
    (st : Stable (erase G (· ∈ s)) P)
    (locked : ∀ p ∈ slice (erase G (· ∈ s)) P, ∀ x ∈ s, Full (p ∘ z x)) :
    Law (slice (erase G (· ∈ s)) P) z s := by
  intro t sub x hx ne
  have eq : avoiding (slice (erase G (· ∈ s)) P) z t = slice (net G s z t) P := by
    ext p
    simp only [avoiding,slice,Finset.mem_filter,f.proper sub]
    tauto
  refine four_fifths (f.divides d sub hx ne) ?_ (f.edges d hx) ?_
  · rw [eq]
    exact (st.larger sub_net).closed
  · intro p hp
    exact locked p (in_avoiding hp) x hx

theorem Family.product (f : Family R s z) (d : Triple.Atlas R)
    (st : Stable (erase G (· ∈ s)) P)
    (locked : ∀ p ∈ slice (erase G (· ∈ s)) P, ∀ x ∈ s, Full (p ∘ z x)) :
    5 ^ s.card * (hit (slice (erase G (· ∈ s)) P) z s).card =
      (slice (erase G (· ∈ s)) P).card :=
  (f.law d st locked).product

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
