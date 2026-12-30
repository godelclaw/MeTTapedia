import MettapediaFourColor.LocalPortTallySupport

/-!
# The two opposite corners of an edge give a cycle
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} {X Y : W → Prop} {x i j : W}
variable [G.LocallyFinite] {R : Data G} {z : W → F2}


def tip (R : Data G) (d : G.Dart) := (R.vertexRotation d).snd

omit [G.LocallyFinite] in
theorem to_tip (R : Data G) (d : G.Dart) : G.Adj d.fst (tip R d) := by
  simpa only [tip,R.vertexRotation_fst] using (R.vertexRotation d).adj

omit [G.LocallyFinite] in
theorem before (t : Triangular R) (d : G.Dart) :
    tip R d.symm = (R.vertexRotation.symm d).snd := by
  have a := R.vertexRotation.symm_apply_eq.mpr (t d).symm
  have e := congrArg (fun w : G.Dart => w.snd) a
  change _ = (R.vertexRotation _).fst at e
  rw [R.vertexRotation_fst] at e
  exact e.symm

def jump (R : Data G) (z : W → F2) (d : G.Dart) := z (tip R d) + z (tip R d.symm)

omit [G.LocallyFinite] in
theorem flip (R : Data G) (z : W → F2) (d : G.Dart) : jump R z d.symm = jump R z d := by
  simp only [jump,Dart.symm_symm,add_comm]

def read (R : Data G) (X : W → Prop) (z : W → F2) (d : G.Dart) :=
  if X d.snd then z (tip R d) else z d.snd

def Sparse (G : SimpleGraph W) (X : W → Prop) :=
  ∀ ⦃i j k⦄, G.Adj i j → G.Adj j k → G.Adj i k → X i → X j → ¬ X k

theorem look (t : Triangular R) (s : Sparse G X) (d : G.Dart)
    (a : X d.fst) (b : X d.snd) : ¬ X (tip R d) :=
  s d.adj (consecutive_adjacent R t d) (to_tip R d) a b

theorem incident (t : Triangular R) (s : Sparse G X)
    (flat : Steady G (fun i => ¬ X i) z) (d : G.Dart) (a : X d.fst) :
    read R X z d + read R X z (R.vertexRotation.symm d) =
      if X d.snd then jump R z d else 0 := by
  let c := R.vertexRotation.symm d
  have ca : X c.fst := (previous_fst R d).symm ▸ a
  have ce : tip R c = d.snd := by simp [tip,c]
  have add (l : F2) : l + l = 0 := by revert l; decide
  change read _ _ _ d + read _ _ _ c = _
  unfold read
  by_cases b : X d.snd
  · have off : ¬X c.snd := fun l => look t s c ca l (ce.symm ▸ b)
    rw [ite_eq_left b,ite_eq_right off,ite_eq_left b,jump,before t d]
  rw [ite_eq_right b,ite_eq_right b]
  split
  · rw [ce,add]
  next off =>
    have e : G.Adj c.snd d.snd := ce ▸ consecutive_adjacent R t c
    rw [flat e off b,add]

end
end FourColor.Augment.Local.Port.Vertex.Tally
