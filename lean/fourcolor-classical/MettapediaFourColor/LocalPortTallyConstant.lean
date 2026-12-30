import MettapediaFourColor.LocalPortTallyJump
import MettapediaFourColor.FacialStarCompletion

/-!
# When a hidden selection gives no edges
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


def value (R : Data G) (X : W → Prop) (z : W → F2) (d : G.Dart) :=
  if X d.fst then read R X z d else z d.fst

variable (t : Triangular R) (s : Sparse G X) (flat : Steady G (fun i => ¬ X i) z)
  (zero : ∀ d : G.Dart, X d.fst → X d.snd → jump R z d = 0)

omit [G.LocallyFinite] in
include flat zero in
theorem across (d : G.Dart) : value R X z d = value R X z d.symm := by
  unfold value read
  simp only [show d.symm.fst = d.snd from rfl,show d.symm.snd = d.fst from rfl]
  by_cases a : X d.fst
  · by_cases b : X d.snd
    · have h := zero d a b
      simp only [ite_eq_left a,ite_eq_left b]
      exact (show ∀ u v : F2, u+v=0 → u=v by decide) _ _ h
    simp [a,b]
  by_cases b : X d.snd
  · simp [a,b]
  simpa only [ite_eq_right a,ite_eq_right b] using flat d.adj a b

include t s flat zero

theorem next (d : G.Dart) : value R X z (R.vertexRotation d) = value R X z d := by
  unfold value
  rw [R.vertexRotation_fst]
  by_cases h : X d.fst
  · rw [ite_eq_left h,ite_eq_left h]
    have a : X (R.vertexRotation d).fst := (R.vertexRotation_fst d).symm ▸ h
    have m := incident t s flat (R.vertexRotation d) a
    rw [Equiv.symm_apply_apply] at m
    apply (show ∀ u v : F2, u+v=0 → u=v by decide)
    rw [m]
    split
    · exact zero _ a ‹_›
    rfl
  simp [h]

variable [Finite W] (cyc : R.IsVertexwiseCyclic)
include cyc

theorem at_site (d e : G.Dart) (h : e.fst = d.fst) :
    value R X z d = value R X z e := by
  obtain ⟨k,hk,rfl⟩ := FacialStarCompletion.covers R cyc d e h
  clear h hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,next t s flat zero,← ih]

theorem vanish (con : G.Connected) (pos : ∀ v, 0 < G.degree v)
    (out : ∀ i, X i → z i = 0) (o : ¬ X x) (h : z x = 0) : z = 0 := by
  choose v a using fun i => (G.degree_pos_iff_exists_adj i).mp (pos i)
  let d : W → G.Dart := fun i => ⟨(i,v i),a i⟩
  have adj (i j) (e : G.Adj i j) : value R X z (d i) = value R X z (d j) := by
    let l : G.Dart := ⟨(i,j),e⟩
    exact (at_site t s flat zero cyc (d i) l rfl).trans
      ((across flat zero l).trans (at_site t s flat zero cyc l.symm (d j) rfl))
  funext i
  by_cases m : X i
  · exact out i m
  have route := con i x
  rw [reachable_iff_reflTransGen] at route
  have f : value R X z (d i) = value R X z (d x) := by
    clear o h
    induction route with
    | refl => rfl
    | tail _ e ih => exact ih.trans (adj _ _ e)
  simpa only [Pi.zero_apply,value,show (d i).fst = i from rfl,show (d x).fst = x from rfl,
    ite_eq_right m,ite_eq_right o,h] using f

end
end FourColor.Augment.Local.Port.Vertex.Tally
