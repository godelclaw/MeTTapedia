import MettapediaFourColor.LocalPortCluster

/-!
# The boundary of one region is unchanged by contracting others

Keep precisely edges whose ends have distinct labels. For a region
K labelled c, its outgoing darts have the same cyclic order as when
only K is contracted. Indeed the preceding retained dart in a
triangle is unchanged whenever that dart still survives. Thus the
one-region theorem applies even to adjacent regions.
-/
namespace FourColor.Augment.Local.Port.Region
open Equiv Equiv.Perm SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap QuotientDartGeometry SingleClusterQuotient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

theorem previous {D : Type*} (p : Perm D) {s t : D → Prop} (sub : ∀ i, t i → s i)
    {d : D} (a : s d) (b : t d) (live : t (TriangleFaceRestriction.previous p s ⟨d, a⟩).val) :
    (TriangleFaceRestriction.previous p s ⟨d, a⟩).val =
      (TriangleFaceRestriction.previous p t ⟨d, b⟩).val := by
  by_cases h : s (p (p d))
  · simp only [TriangleFaceRestriction.previous,dite_eq_left h] at live ⊢
    rw [dite_eq_left live]
  have no := mt (sub _) h
  by_cases j : s (p d)
  · simp only [TriangleFaceRestriction.previous,dite_eq_right h,dite_eq_left j,
      dite_eq_right no] at live ⊢
    rw [dite_eq_left live]
  simp only [TriangleFaceRestriction.previous,dite_eq_right h,dite_eq_right no,
    dite_eq_right j,dite_eq_right (mt (sub _) j)]

variable {V W : Type} {G : SimpleGraph V} (R : Data G) (tri : Triangular R)
  (q : V → W)

abbrev RegionOf (c : W) := {v | q v = c}
abbrev Darts (G : SimpleGraph V) (q : V → W) := {d : G.Dart // keep q d}
abbrev one (c : W) := SingleClusterQuotient.quotient (RegionOf q c)

theorem sub (c : W) (d : G.Dart) (alive : keep q d) : keep (one q c) d := by
  intro eq
  rcases (quotient_eq (RegionOf q c)).mp eq with e|⟨h,g⟩
  · exact d.adj.ne e
  exact alive (Eq.trans h (Eq.symm g))

theorem survives {c : W} (d : Darts G (one q c)) (atC : q d.val.fst = c) : keep q d.val := by
  intro bad
  exact d.property ((quotient_eq (RegionOf q c)).mpr (.inr ⟨atC,bad.symm.trans atC⟩))

theorem single_label {c : W} (d : Darts G (one q c)) :
    q ((carrier R tri (one q c)).node d).val.fst = c ↔ q d.val.fst = c := by
  change _ ∈ RegionOf q c ↔ _ ∈ RegionOf q c
  rw [← quotient_none,← quotient_none]
  exact iff_of_eq (congrArg (· = none) (label_node R tri (one q c) d))

theorem step {c : W} (d : Darts G (one q c)) (atC : q d.val.fst = c) :
    ((carrier R tri (one q c)).node d).val =
      ((carrier R tri q).node ⟨d.val,survives q d atC⟩).val := by
  have y := survives q _ ((single_label R tri q d).mpr atC)
  let p := (original R).face
  let v := (TriangleFaceRestriction.previous p (keep (one q c)) d).val
  have held : keep q v := Ne.symm y
  exact congrArg (original R).edge
    (previous p (sub q c) d.property (survives q d atC) held)

end
end FourColor.Augment.Local.Port.Region
