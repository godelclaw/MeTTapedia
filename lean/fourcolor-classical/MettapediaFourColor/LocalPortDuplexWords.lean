import MettapediaFourColor.LocalPortDuplexOrbit

/-!
# Two words in the six-site chamber and one forbidden overlap
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Duplex
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore RimWord Port.Dual.Moment
variable {W : Type} {G H : SimpleGraph W} {x y i j : W} {p q r : W → Ink}
  {a b c d e f t : Ink} {z : Fin 6 → W} {S : Finset (W → Ink)}
  {w : Word 6}

def seed (a b c : Ink) : Word 6 := ![a,b,a,c,b,c]
def goal (a b c d : Ink) : Word 6 := ![a,b,c,d,b,c]

theorem formula (w : Word 6) : Six.signature w =
    (if w 0 = w 2 then 2 else 0) +
    (if w 0 = w 3 then 4 else 0) +
    (if w 0 = w 4 then 8 else 0) +
    (if w 1 = w 3 then 64 else 0) +
    (if w 1 = w 4 then 128 else 0) +
    (if w 1 = w 5 then 256 else 0) +
    (if w 2 = w 4 then 1024 else 0) +
    (if w 2 = w 5 then 2048 else 0) +
    (if w 3 = w 5 then 8192 else 0) := rfl

theorem starting (m : Names a b c d) (ok : RimWord.Proper w)
    (h : Six.signature w = 8322) : ∃ u : Equiv.Perm Ink, w = u ∘ seed a b c := by
  have v := marks w
  dsimp only at v
  rw [h] at v
  have q : w 0 = w 2 ∧ w 0 ≠ w 3 ∧ w 0 ≠ w 4 ∧ w 1 ≠ w 3 ∧ w 3 = w 5 := by
    simpa [flag,eqFee] using And.intro v.1 (And.intro v.2.1 (And.intro v.2.2.1
      (And.intro v.2.2.2.1 v.2.2.2.2.2.2)))
  obtain ⟨e0,e3,e4,e1,e5⟩ := q
  have v0 : w 0 ≠ w 1 := ok 0
  have k : w 1 = w 4 := by
    rw [formula] at h
    by_contra f
    simp [← e0,← e5,e3,e4,e1,f] at h
  have four : Names (w 0) (w 1) (w 3) (w 0 + w 1 + w 3) := by
    have r := (show ∀ x y z : Ink, x ≠ y → x ≠ z → y ≠ z →
      x ≠ x+y+z ∧ y ≠ x+y+z ∧ z ≠ x+y+z by decide +kernel) _ _ _ v0 e3 e1
    exact ⟨v0,e3,r.1,e1,r.2.1,r.2.2⟩
  obtain ⟨u,i,j,l,_⟩ := permute m four
  refine ⟨u,?_⟩
  funext t
  fin_cases t
  exacts [i.symm,j.symm,e0.symm.trans i.symm,l.symm,k.symm.trans j.symm,e5.symm.trans l.symm]

theorem full_key (m : Names a b c d) : Six.signature (goal a b c d) = 2176 := by
  rw [formula]
  simp [goal,m.ac,m.ab,m.ad,m.bc,m.bd,m.bc.symm,m.cd.symm]

theorem empty_key (m : Names a b c d) : Six.signature (![a,b,c,d,a,d] : Word 6) = 8200 := by
  rw [formula]
  simp [m.ac,m.ad,m.bd,m.ab.symm,m.ac.symm,m.cd]

theorem full_inj (m : Names a b c d) (u v : Equiv.Perm Ink)
    (e : u ∘ goal a b c d = v ∘ goal a b c d) : u = v := by
  ext1 t
  rcases m.cover t with rfl|rfl|rfl|rfl
  exacts [congrFun e 0,congrFun e 1,congrFun e 2,congrFun e 3]

end
end FourColor.Augment.Local.Port.Vertex.Tally.Duplex
