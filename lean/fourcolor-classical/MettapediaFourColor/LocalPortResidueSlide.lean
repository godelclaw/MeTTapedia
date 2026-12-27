import MettapediaFourColor.LocalPortResidueContact

/-!
# Three single displacements on a pentagon

Unless immediate filling works, every name is present. Three occur
once. For any one of these names the new class is obtained by
moving its unique representative on the rim to the centre.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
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
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)

open Layer.Bend LowFaces
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

variable {S A : Face D → Prop} {a c k : Face D → F2}


variable {F H : SimpleGraph V} {i₀ j₀ u₀ v₀ : V}


open Junction.Opposite SphericalTurns



def freq (D : Data G) (p : Face D → Ink) (u : Face D) (name : Ink) :=
  ((Dual.rim D u).filter fun d => p (outer D d) = name).card

theorem singletons (h : small D u) (all : ∀ i, 0 < freq D p u i) :
    ∃ b, freq D p u b = 2 ∧ ∀ i, i ≠ b → freq D p u i = 1 := by
  let c := freq D p u
  have cap : ∑ i, c i = 5 := by
    change (∑ i : Ink, ((Dual.rim D u).filter fun d => p (outer D d) = i).card) = 5
    exact (Finset.sum_card_fiberwise_eq_card_filter _ _ _).trans (by
      simp only [Finset.mem_univ,Finset.filter_true]
      exact h)
  let d (i : Ink) := c i - 1
  have plus (i : Ink) : c i = d i + 1 := (Nat.sub_add_cancel (all i)).symm
  have one : ∑ i, d i = 1 := by
    simp_rw [plus] at cap
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      show Fintype.card Ink = 4 by decide] at cap
    change (∑ i, d i) + 4 = 5 at cap
    exact Nat.add_right_cancel (show (∑ i, d i) + 4 = 1 + 4 from cap)
  obtain ⟨b,hb⟩ : ∃ b, d b ≠ 0 := by
    by_contra! e
    simp [e] at one
  rw [← Finset.add_sum_erase _ d (Finset.mem_univ b)] at one
  have db := plus b
  change ∃ b, c b = 2 ∧ ∀ i, i ≠ b → c i = 1
  refine ⟨b,by omega,?_⟩
  intro i ne
  have few := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _)
    (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ i⟩)
  rw [plus]
  omega

include sphere in
theorem one_shift {b : Ink} (once : freq D p u b = 1) :
    ∃ v, (dualGraph D).Adj u v ∧ p v = b ∧ ∀ x,
      reserveAt D p u b x ↔ x = u ∨ (p x = b ∧ x ≠ v) := by
  unfold freq at once
  obtain ⟨d,hd⟩ := Finset.card_eq_one.mp once
  have e := Finset.mem_filter.mp (hd.symm ▸ Finset.mem_singleton_self d :
    d ∈ (Dual.rim D u).filter fun n => p (outer D n) = b)
  have l := (Dual.on_rim _).mp e.1
  have adj : (dualGraph D).Adj u (outer D d) := by
    rw [← l]
    exact SideBit.link sphere _
  refine ⟨_,adj,e.2,fun x => or_congr Iff.rfl ?_⟩
  constructor
  · exact fun ⟨a,r⟩ => ⟨a,fun z => r (z.symm ▸ adj)⟩
  rintro ⟨a,ne⟩
  refine ⟨a,?_⟩
  rintro ⟨_,n,_,j,z⟩
  have ins : n ∈ (Dual.rim D u).filter fun t => p (outer D t) = b :=
    Finset.mem_filter.mpr ⟨(Dual.on_rim _).mpr j,z ▸ a⟩
  rw [hd,Finset.mem_singleton] at ins
  exact ne (z.symm.trans (congrArg (outer D) ins))

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
