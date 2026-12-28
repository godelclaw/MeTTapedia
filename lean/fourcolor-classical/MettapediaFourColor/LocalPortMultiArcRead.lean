import MettapediaFourColor.LocalPortMultiArcAddress

/-!
# Reading and separating the remaining vertices
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {n k s : ℕ} [NeZero k] [NeZero s]
namespace MultiArc

section
variable {V : Type} {G : SimpleGraph V}

def hidden (keep : Index n → Bool) (R : Data G) (d : G.Dart) (v : V) :=
  v = d.fst ∨ ∃ i, keep i = false ∧ v = petal R d (-i)

def graph (keep : Index n → Bool) (R : Data G) (d : G.Dart) : SimpleGraph V where
  Adj v w := ¬ hidden keep R d v ∧ ¬ hidden keep R d w ∧ G.Adj v w
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

theorem subset {R : Data G} {d : G.Dart} {keep : Index n → Bool} {v} (h : hidden keep R d v) : v ∈ core G d.fst := by
  rcases h with eq|⟨i,_,rfl⟩
  · exact .inl eq
  exact .inr (petal_adjacent R d _)

end

variable {keep : Index n → Bool} {O : Layout n s} {L : Layout n k}
  (a : Align keep O L)
  {V : Type} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : Index n, G.degree (petal R d (-i)) = L.width i + 4)

local notation "z" => L.z geo d degree profile a.full
local notation "P" => (fun i : Index n => petal R d (-i))

include geo degree in
theorem hidden_iff (i : Index n) : hidden keep R d (P i) ↔ keep i = false := by
  refine ⟨?_,fun h => .inr ⟨i,h,rfl⟩⟩
  rintro (h|⟨j,r,h⟩)
  · exact False.elim ((petal_adjacent R d _).ne h.symm)
  exact (neg_injective (petal_injective R d geo.cyclic degree h)).symm ▸ r

include geo degree in
theorem visible {v} (off : ¬ hidden keep R d v) :
    v ∉ core G d.fst ∨ ∃ i, keep i ∧ v = P i := by
  by_cases near : G.Adj d.fst v
  · obtain ⟨i,e⟩ := WheelNeighborhood.covers R d geo.cyclic degree near
    have read : v = P (-i) := by change v = petal R d (- -i); rw [neg_neg]; exact e.symm
    exact .inr ⟨-i,Bool.eq_true_of_not_eq_false fun h => off (.inr ⟨_,h,read⟩),read⟩
  exact .inl (fun h => off (.inl (Or.resolve_right h near)))

abbrev boundary (j) := Sum.elim (P) z (word a j)

local notation "b" => boundary a geo d degree profile

theorem at_pin {i} (h : keep i) : b (pin keep O i) = P i := by
  unfold boundary
  rw [word_pin a h]
  rfl

theorem read {i} (h : keep i = false) {t : ℕ} (ht : t ≤ O.width i) :
    b (O.slot i t) = z (L.slot i t) := by
  unfold boundary
  rw [word_leaf a h ht]
  rfl

theorem off (j) : ¬ hidden keep R d (b j) := by
  unfold boundary
  cases h : word a j with
  | inl i =>
    have t := word_mem a h
    exact fun m => Bool.noConfusion (t.symm.trans ((hidden_iff geo d degree i).mp m))
  | inr i => exact fun m => (L.outermost geo d degree profile a.full i).1 (subset m)

theorem distinct : Function.Injective b := by
  have inj : Function.Injective (Sum.elim (P) z) := by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (neg_injective (petal_injective R d geo.cyclic degree e))
    · have eq : P i = z j := e
      exact False.elim ((L.outermost geo d degree profile a.full j).1
        (.inr (eq ▸ petal_adjacent R d (-i))))
    · have eq : z i = P j := e
      exact False.elim ((L.outermost geo d degree profile a.full i).1
        (.inr (eq.symm ▸ petal_adjacent R d (-j))))
    exact congrArg Sum.inr (L.separate geo d degree profile a.full e)
  exact inj.comp (word_injective a)

end MultiArc
end
end FourColor.Augment.Local.Port.Wheel
