import MettapediaFourColor.EvenWheelListRepair
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card

/-!
# Joint reconstruction after an even-wheel contraction

The exterior is an arbitrary graph. A hub and an even cycle of petals are
attached to it. Every petal's exterior neighbours belong to a shared set of
hats or are its designated free neighbour. The hats are independent in the
exterior. Contracting the connected hub/petal/hat cluster gives the smaller
graph. Every proper colouring of that graph reconstructs with the same
complete exterior witness, using the uniform even-cycle list argument.
The cluster is connected when every contracted hat meets a petal, as proved
below. Reconstruction itself does not require that additional condition.

All supply conditions here are graph incidences or nonincidences. No good
colouring or successful exchange is assumed. The connection from a plane
degree pattern to these conditions is a separate geometric obligation.

The underlying even-wheel reconstruction is due to Philip Franklin (1922).
-/

namespace FourColor.EvenWheelJointRepair

open SimpleGraph Color

variable {V : Type*} {n : ℕ}

abbrev Vertex (V : Type*) (n : ℕ) := V ⊕ Option (Fin (n + 2))

def target (H : SimpleGraph V) (attach : Fin (n + 2) → Set V) :
    SimpleGraph (Vertex V n) where
  Adj
    | .inl u, .inl v => H.Adj u v
    | .inl v, .inr (some i) | .inr (some i), .inl v => v ∈ attach i
    | .inl _, .inr none | .inr none, .inl _ => False
    | .inr (some i), .inr (some j) => (cycleGraph (n + 2)).Adj i j
    | .inr none, .inr (some _) | .inr (some _), .inr none => True
    | .inr none, .inr none => False
  symm := ⟨by
    rintro (u | (_ | i)) (v | (_ | j)) h <;>
      first | exact H.adj_symm h | exact (cycleGraph (n + 2)).adj_symm h | exact h⟩
  loopless := ⟨by
    rintro (u | (_ | i)) h
    · exact H.loopless.irrefl _ h
    · exact h
    · exact (cycleGraph (n + 2)).loopless.irrefl _ h⟩

instance (H : SimpleGraph V) (attach : Fin (n + 2) → Set V)
    [DecidableRel H.Adj] [∀ i, DecidablePred (· ∈ attach i)] :
    DecidableRel (target H attach).Adj := by
  rintro (u | (_ | i)) (v | (_ | j)) <;> dsimp only [target] <;> infer_instance

noncomputable def quotient (hats : Set V) : Vertex V n → Option {v : V // v ∉ hats} := by
  classical
  exact fun
    | .inl v => if h : v ∈ hats then none else some ⟨v, h⟩
    | .inr _ => none

noncomputable def source (H : SimpleGraph V) (attach : Fin (n + 2) → Set V)
    (hats : Set V) : SimpleGraph (Option {v : V // v ∉ hats}) :=
  (target H attach).map (quotient (n := n) hats)

theorem quotient_core (hats : Set V) (i : Option (Fin (n + 2))) :
    quotient (n := n) hats (.inr i) = none := rfl

theorem quotient_hat (hats : Set V) (v : V) (h : v ∈ hats) :
    quotient (n := n) hats (.inl v) = none := by simp [quotient, h]

theorem quotient_outside (hats : Set V) (v : V) (h : v ∉ hats) :
    quotient (n := n) hats (.inl v) = some ⟨v, h⟩ := by simp [quotient, h]

theorem quotient_surjective (hats : Set V) :
    Function.Surjective (quotient (n := n) hats) := by
  rintro (_ | v)
  · exact ⟨.inr none, rfl⟩
  · exact ⟨.inl v.val, quotient_outside hats v.val v.property⟩

/-- The collapsed fibre is one actual connected piece, supplied by the
incidences of the hats. Other fibres are unchanged single vertices. -/
theorem contracted_cluster_connected (H : SimpleGraph V)
    (attach : Fin (n + 2) → Set V) (hats : Set V)
    (incident : ∀ v ∈ hats, ∃ i, v ∈ attach i) :
    ((target H attach).induce {u | quotient (n := n) hats u = none}).Connected := by
  classical
  let K := {u : Vertex V n | quotient (n := n) hats u = none}
  let center : K := ⟨.inr none, rfl⟩
  have reaches (x : K) : ((target H attach).induce K).Reachable x center := by
    obtain ⟨x, hx⟩ := x
    rcases x with v | (_ | i)
    · change quotient (n := n) hats (.inl v) = none at hx
      have hat : v ∈ hats := by
        by_contra hv
        simp [quotient_outside _ _ hv] at hx
      obtain ⟨i, hi⟩ := incident v hat
      let middle : K := ⟨.inr (some i), rfl⟩
      have first : ((target H attach).induce K).Adj ⟨.inl v, hx⟩ middle := hi
      have second : ((target H attach).induce K).Adj middle center := True.intro
      exact first.reachable.trans second.reachable
    · exact .refl center
    · exact (show ((target H attach).induce K).Adj ⟨.inr (some i), hx⟩ center
        from True.intro).reachable
  let : Nonempty K := ⟨center⟩
  exact ⟨fun x y => (reaches x).trans (reaches y).symm⟩

/-- All retained incidences survive, including exterior edges between ports. -/
theorem retained_proper (H : SimpleGraph V) (attach : Fin (n + 2) → Set V)
    (hats : Set V) (independent : ∀ u ∈ hats, ∀ v ∈ hats, ¬ H.Adj u v)
    (C : (source H attach hats).Coloring Color) (u v : V) (edge : H.Adj u v) :
    C (quotient (n := n) hats (.inl u)) ≠ C (quotient (n := n) hats (.inl v)) := by
  classical
  apply C.valid
  apply map_adj_apply' (show (target H attach).Adj (.inl u) (.inl v) from edge)
  by_cases hu : u ∈ hats <;> by_cases hv : v ∈ hats
  · exact False.elim (independent u hu v hv edge)
  · simp [quotient_hat _ _ hu, quotient_outside _ _ hv]
  · simp [quotient_hat _ _ hv, quotient_outside _ _ hu]
  · simp only [quotient_outside _ _ hu, quotient_outside _ _ hv, ne_eq,
      Option.some.injEq, Subtype.mk.injEq]
    exact edge.ne

/-- Reconstruction retains the same whole exterior colouring and hub colour.
The circumference and the exterior size are unrestricted. -/
theorem reconstruct (H : SimpleGraph V) (attach : Fin (n + 2) → Set V)
    (hats : Set V) (free : Fin (n + 2) → V)
    (even : Even (n + 2))
    (independent : ∀ u ∈ hats, ∀ v ∈ hats, ¬ H.Adj u v)
    (ports : ∀ i v, v ∈ attach i → v ∈ hats ∨ v = free i)
    (free_attached : ∀ i, free i ∈ attach i) (free_outside : ∀ i, free i ∉ hats)
    (C : (source H attach hats).Coloring Color) :
    ∃ full : (target H attach).Coloring Color,
      (∀ v, full (.inl v) = C (quotient (n := n) hats (.inl v))) ∧ full (.inr none) = C none := by
  classical
  let blocked := fun i => C (quotient (n := n) hats (.inl (free i)))
  have nonzero (i) : blocked i ≠ C none := by
    apply C.valid
    apply map_adj_apply' (show (target H attach).Adj (.inl (free i)) (.inr (some i))
      from free_attached i)
    simp [quotient_outside _ _ (free_outside i), quotient_core]
  obtain ⟨cycle, avoids⟩ := EvenWheelListRepair.repair (C none) even blocked nonzero
  let value : Vertex V n → Color
    | .inl v => C (quotient (n := n) hats (.inl v))
    | .inr none => C none
    | .inr (some i) => cycle i
  have avoids_ports (i v) (h : v ∈ attach i) : cycle i ≠ value (.inl v) := by
    rcases ports i v h with hat | rfl
    · simpa only [value, quotient_hat _ _ hat] using (avoids i).1
    · exact (avoids i).2
  have proper : ∀ u v, (target H attach).Adj u v → value u ≠ value v := by
    rintro (u | (_ | i)) (v | (_ | j)) edge
    · exact retained_proper H attach hats independent C u v edge
    · exact False.elim edge
    · exact (avoids_ports j u edge).symm
    · exact False.elim edge
    · exact False.elim edge
    · exact (avoids j).1.symm
    · exact avoids_ports i v edge
    · exact (avoids i).1
    · exact cycle.valid edge
  exact ⟨.mk value (fun edge => proper _ _ edge), fun _ => rfl, rfl⟩

/-- The explicit quotient has strictly fewer vertices than the target. -/
theorem strict_descent [Fintype V] (hats : Set V) [DecidablePred (· ∈ hats)] :
    Fintype.card (Option {v : V // v ∉ hats}) < Fintype.card (Vertex V n) := by
  have bound := Fintype.card_subtype_le (fun v : V => v ∉ hats)
  simp only [Fintype.card_option, Vertex, Fintype.card_sum, Fintype.card_fin]
  omega

end FourColor.EvenWheelJointRepair
