import MettapediaFourColor.LocalPortSevenChords

/-!
# Choosing a mobile start at either end of a prescribed rim edge

Give sites 1,3,5 one colour. If the rim uses four colours, the
other four positions use each of three colours and repeat just one.
Sites 6 and 0 are adjacent, so at least one of them is a singleton,
and there is another singleton elsewhere.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}

open RimWord Seven
variable {d : I → G.Dart} {w : W}
namespace Cycle

def mobile (D : Data G) (u : Face D) (m : G.Dart) :=
  ∃ f, Opened G m.fst m.snd f ∧ 4 ≤ ((rim D u).filter (Visit D u m f)).card

private theorem two : ∀ a b x y z : Ink, a ≠ z → b ≠ a → b ≠ x → b ≠ y → b ≠ z →
    let w : W := ![a,b,x,b,y,b,z]
    (freeAt w 0 ∧ (freeAt w 2 ∨ freeAt w 4 ∨ freeAt w 6)) ∨
    (freeAt w 6 ∧ (freeAt w 2 ∨ freeAt w 4)) := by
  unfold freeAt
  decide +kernel

theorem possible (adj : Proper w) (a : w 3 = w 1) (b : w 5 = w 1) :
    ∃ i j : I, (i = 0 ∨ i = 6) ∧ i ≠ j ∧ freeAt w i ∧ freeAt w j := by
  have eq : ![w 0,w 1,w 2,w 1,w 4,w 1,w 6] = w := by
    funext j
    fin_cases j <;> first | rfl | exact a.symm | exact b.symm
  have l := two (w 0) (w 1) (w 2) (w 4) (w 6) (show w 0 ≠ w 6 from (adj 6).symm)
    (adj 0).symm (adj 1) (a ▸ (show w 3 ≠ w 4 from adj 3)) (b ▸ (show w 5 ≠ w 6 from adj 5))
  dsimp only at l
  rw [eq] at l
  rcases l with ⟨e,z|z|z⟩|⟨e,z|z⟩
  · exact ⟨0,2,.inl rfl,by decide,e,z⟩
  · exact ⟨0,4,.inl rfl,by decide,e,z⟩
  · exact ⟨0,6,.inl rfl,by decide,e,z⟩
  · exact ⟨6,2,.inr rfl,by decide,e,z⟩
  exact ⟨6,4,.inr rfl,by decide,e,z⟩

include sphere in
theorem mobile_of_pair (g : Geometry G) (c : Cycle D u d) (ok : Vertex.Proper (disk D u) p)
    {i j : I} (ne : i ≠ j) (fi : freeAt (word D d p) i) (fj : freeAt (word D d p) j) :
    mobile D u (d i) := by
  obtain ⟨a,z⟩ := fi
  have v := centre_ok (m := d i) (b := a) ok (by
    intro l mem n
    obtain ⟨j,rfl⟩ := c.onto l mem
    exact z j fun eq => n (congrArg d eq))
  obtain ⟨o,t⟩ := project D sphere g (d i).adj v
  have y : Model D u p (d i) _ := ⟨c.mem _,o,_,t,centre_off _ _ _⟩
  have x : Offered D u (d i) _ d (word D d p) := ⟨p,⟨_,_,y,.refl⟩,rfl⟩
  exact ⟨_,o,four_of_pair sphere g c x ne ⟨a,z⟩ fj⟩

include sphere in
theorem mobile_of_pin (g : Geometry G) (c : Cycle D u d) (ok : Vertex.Proper (disk D u) p)
    (a : word D d p 3 = word D d p 1) (b : word D d p 5 = word D d p 1) :
    mobile D u (d 0) ∨ mobile D u (d 6) := by
  obtain ⟨i,j,h,ne,x,y⟩ := possible (w := word D d p) (fun l => ok (pair sphere g c l)) a b
  have m := mobile_of_pair sphere g c ok ne x y
  rcases h with rfl|rfl
  · exact .inl m
  exact .inr m

end Cycle


end
end FourColor.Augment.Local.Port.Dual
