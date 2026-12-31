import MettapediaFourColor.LocalCrossCircuit

/-!
# Every vertex on a circuit has a unique successor and predecessor
-/
namespace FourColor.Augment.Local.Sign.Net.Crossing
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

open GoertzelV24StellarDualStructure
attribute [local instance] Classical.propDecidable
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (sph : BridgelessSphericalCubicMapData R)
  (m : R.D) (b : R.D → Prop)

variable {T : Set R.D} {d e : R.D}

def along (T : Set R.D) (d : R.D) :=
  Relation.ReflTransGen (Step R d (fun i => i ∉ T)) (R.vertOf (R.alpha d))

theorem Circuit.first (c : Circuit R T) (hd : d ∈ T) (he : e ∈ T) (ne : d ≠ e) :
    along R (T \ {e}) d (R.vertOf e) := by
  let L := along R (T \ {e}) d
  have aux {i} (h : along R T d i) : L i ∨ L (R.vertOf e) := by
    induction h with
    | refl => exact .inl .refl
    | tail _ step ih =>
      obtain ⟨k,off,inside,rfl,rfl⟩ := step
      rcases ih with ok|done
      · by_cases eq : k = e
        · exact .inr (eq ▸ ok)
        exact .inl (Relation.ReflTransGen.tail ok ⟨k,off,
          not_not.mpr (show k ∈ T \ {e} from ⟨not_not.mp inside,eq⟩),rfl,rfl⟩)
      exact .inr done
  exact (aux (c.lap _ hd)).resolve_left (c.need d hd e he ne)

theorem Circuit.exit (c : Circuit R T) (hd : d ∈ T) (he : e ∈ T)
    (same : R.vertOf d = R.vertOf e) : d = e := by
  by_contra ne
  exact c.need d hd e he ne (same.symm ▸ (c.first R hd he ne) :
    along R (T \ {e}) d (R.vertOf d))

theorem Circuit.enter (c : Circuit R T) (hd : d ∈ T) (he : e ∈ T)
    (same : R.vertOf (R.alpha d) = R.vertOf (R.alpha e)) : d = e := by
  by_contra ne
  apply c.need d hd e he ne
  have aux {i} (h : along R T d i) : along R (T \ {e}) d i := by
    induction h with
    | refl => exact .refl
    | tail _ step ih =>
      obtain ⟨k,off,inside,rfl,rfl⟩ := step
      by_cases eq : k = e
      · subst k
        rw [← same]
        exact .refl
      exact Relation.ReflTransGen.tail ih ⟨k,off,
        not_not.mpr (show k ∈ T \ {e} from ⟨not_not.mp inside,eq⟩),rfl,rfl⟩
  exact aux (c.lap _ hd)

theorem Circuit.connected (c : Circuit R T) (hd : d ∈ T) (he : e ∈ T) :
    along R T d (R.vertOf e) := by
  by_cases ne : d = e
  · subst e
    exact c.lap _ hd
  have aux {i} (h : along R (T \ {e}) d i) : along R T d i := by
    induction h with
    | refl => exact .refl
    | tail _ step ih =>
      obtain ⟨k,off,inside,rfl,rfl⟩ := step
      exact Relation.ReflTransGen.tail ih ⟨k,off,not_not.mpr (not_not.mp inside).1,rfl,rfl⟩
  exact aux (c.first R hd he ne)

end
end FourColor.Augment.Local.Sign.Net.Crossing
