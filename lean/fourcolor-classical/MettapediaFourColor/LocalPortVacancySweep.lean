import MettapediaFourColor.LocalPortVacancyTurn
import MettapediaFourColor.LocalPortTurnEuler

/-!
# One switch per pentagon suffices along a whole forest

The forest is chosen without any colours. Visit leaves before parents.
Each move sees the current complement and its actual Kempe components.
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
  {t s u : Finset W} {h x y : W} {p q r : W → Ink}

namespace Vacancy

variable [G.LocallyFinite] [DecidableEq W]

inductive Grows (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) : Finset W → Prop
  | start : Grows G s s
  | add {t : Finset W} {x y : W} : Grows G s t → x ∉ t → y ∈ t →
      G.degree x = 5 → G.Adj x y → Grows G s (Insert.insert x t)

theorem Grows.sub (g : Grows G s t) : s ⊆ t := by
  induction g with
  | start => exact Finset.Subset.refl _
  | add _ _ _ _ _ ih => exact ih.trans (Finset.subset_insert _ _)

def Closed (G : SimpleGraph W) [G.LocallyFinite] (t : Finset W) :=
  ∀ y ∈ t, ∀ x, G.degree x = 5 → G.Adj x y → x ∈ t

theorem forest [Finite W] (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) :
    ∃ t, Grows G s t ∧ Closed G t := by
  let _ := Fintype.ofFinite W
  let choices := (Finset.univ : Finset W).powerset.filter (Grows G s)
  have rule (t) : t ∈ choices ↔ Grows G s t := by simp [choices]
  obtain ⟨t,m,h⟩ := choices.exists_max_image Finset.card ⟨s,(rule _).mpr .start⟩
  have g := (rule t).mp m
  refine ⟨t,g,?_⟩
  intro y my x five e
  by_contra n
  have le := h _ ((rule _).mpr (g.add n my five e))
  rw [Finset.card_insert_of_notMem n] at le
  omega

/-- Each constructor removes precisely one vacancy and uses either zero
or one switch of a whole component in the current exterior. -/
inductive Sweep (R : Data G) (s : Finset W) : Finset W → (W → Ink) → (W → Ink) → ℕ → Prop
  | done {p : W → Ink} : Vertex.Proper (erase G (· ∈ s)) p → Sweep R s s p p 0
  | take {x : W} {t : Finset W} {p q r : W → Ink} {n : ℕ} {z : Fin 5 → W} :
      x ∉ t → z 0 ∈ t → RimAt R x z →
      Vertex.Proper (erase G (· ∈ Insert.insert x t)) p →
      (p = q ∨ Vertex.Step (erase G (· ∈ Insert.insert x t)) p q) →
      q ∘ read z = adjust (p ∘ read z) (Linked (erase G (· ∈ Insert.insert x t)) p (read z) 0 2) →
      Sweep R s t (Function.update q x (spare (q ∘ read z))) r n →
      Sweep R s (Insert.insert x t) p r (n+1)

omit [G.LocallyFinite] in
theorem Sweep.check {n} (h : Sweep R s t p q n) :
    Vertex.Proper (erase G (· ∈ t)) p ∧ Vertex.Proper (erase G (· ∈ s)) q ∧
      t.card = s.card + n := by
  induction h with
  | done ok => exact ⟨ok,ok,rfl⟩
  | take out _ _ ok _ _ _ ih =>
    exact ⟨ok,ih.2.1,by rw [Finset.card_insert_of_notMem out,ih.2.2,Nat.add_assoc]⟩

omit [G.LocallyFinite] in
theorem Sweep.route [Finite W] {n} (h : Sweep R s t p q n) :
    Vertex.Route (erase G (· ∈ t)) p q := by
  induction h with
  | done => exact .refl
  | @take x b p q _ _ z _ _ _ _ k _ w ih =>
    have u : Vertex.Route (erase G (· ∈ Insert.insert x b)) p q :=
      k.elim (fun h => h ▸ Relation.ReflTransGen.refl) Relation.ReflTransGen.single
    exact (u.trans (isolated (Finset.mem_insert_self x b) q (spare (q ∘ read z)))).trans
      (reopen_route (Finset.subset_insert x b) w.check.1 ih)

theorem Grows.sweep [Finite W] (g : Grows G s t) (d : Triple.Atlas R)
    (ok : Vertex.Proper (erase G (· ∈ t)) p) :
    ∃ q, Sweep R s t p q (t.card - s.card) := by
  induction g generalizing p with
  | start =>
    rw [Nat.sub_self]
    exact ⟨p,.done ok⟩
  | @add t x y g out into five e ih =>
    obtain ⟨z,f,h,q,k,l,a⟩ := send_one d five e (Finset.mem_insert_self _ _) ok
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem into),
      Finset.erase_insert out] at a
    obtain ⟨r,j⟩ := ih a
    have le := Finset.card_le_card g.sub
    rw [Finset.card_insert_of_notMem out,show t.card + 1 - s.card = t.card - s.card + 1
      by omega]
    exact ⟨r,.take out (h.symm ▸ into) f ok k l j⟩

end Vacancy
end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
