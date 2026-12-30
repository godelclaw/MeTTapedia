import MettapediaFourColor.LocalPortTallyBoundaryParts

/-!
# The eight visible components
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x i j : W} {p q : W → Ink}
  {a b c d e : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)}

variable [Fintype W]


omit [Fintype W] in
theorem indicated (m : Readout p z a b c d) (i : Fin 5) :
    (p (z i) = a ↔ i = 0 ∨ i = 2) ∧ (p (z i) = b ↔ i = 1) ∧
    (p (z i) = c ↔ i = 3) ∧ (p (z i) = d ↔ i = 4) := by
  have f : p (z i) = row a b c d i := congrFun (readout.mp m).2 i
  rw [f]
  fin_cases i <;> simp [row, m.ab,m.ac,m.ad,m.bc,m.bd,m.cd,
    m.ab.symm,m.ac.symm,m.ad.symm,m.bc.symm,m.bd.symm,m.cd.symm]

def mouths (G : SimpleGraph W) (x : W) (p : W → Ink) (z : Fin 5 → W) (a b : Ink) :=
  ({piece G (sites x p a b) (z 0),piece G (sites x p a b) (z 2)} : Finset (Set W))

theorem rim_pair (r : Ring G x z) (m : Readout p z a b c d) :
    exposed G x p a c ≤ (mouths G x p z a c).card ∧
    exposed G x p a d ≤ (mouths G x p z a d).card := by
  constructor
  · apply upper r
    intro i hi
    have q := indicated m i
    rw [mouths,Finset.mem_insert,Finset.mem_singleton]
    rcases hi.2 with t|t
    · rcases q.1.mp t with rfl|rfl
      · exact .inl rfl
      · exact .inr rfl
    rw [q.2.2.1.mp t]
    exact .inr (same (r.rim 2) (X := sites x p a c)
      ⟨(r.center _).ne.symm,.inl m.second⟩ ⟨(r.center _).ne.symm,.inr m.left⟩).symm
  apply upper r
  intro i hi
  have q := indicated m i
  rw [mouths,Finset.mem_insert,Finset.mem_singleton]
  rcases hi.2 with t|t
  · rcases q.1.mp t with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  rw [q.2.2.2.mp t]
  exact .inl (same (r.rim 4) (X := sites x p a d)
    ⟨(r.center _).ne.symm,.inr m.right⟩ ⟨(r.center _).ne.symm,.inl m.first⟩)

omit [Fintype W] in
theorem two (G : SimpleGraph W) (x : W) (p : W → Ink) (z : Fin 5 → W) (a b : Ink) :
    (mouths G x p z a b).card ≤ 2 :=
  le_trans (Finset.card_insert_le _ _) (by simp)

theorem eight (lock : Locked G x z S) (hp : p ∈ S) (m : Readout p z a b c d) :
    exposed G x p a b ≤ 1 ∧ exposed G x p a c ≤ 2 ∧ exposed G x p a d ≤ 2 ∧
    exposed G x p b c ≤ 1 ∧ exposed G x p b d ≤ 1 ∧ exposed G x p c d ≤ 1 := by
  have k := rim_pair lock.ring m
  have b1 (i) := (indicated m i).2.1.mp
  have c1 (i) := (indicated m i).2.2.1.mp
  have d1 (i) := (indicated m i).2.2.2.mp
  exact ⟨joined lock.ring m,k.1.trans (two ..),k.2.trans (two ..),
    alone lock hp m.bc 1 3 m.gap b1 c1,alone lock hp m.bd 1 4 m.gap b1 d1,
    alone lock hp m.cd 3 4 m.left c1 d1⟩

end
end FourColor.Augment.Local.Port.Vertex.Tally
