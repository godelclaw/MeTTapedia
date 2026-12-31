import MettapediaFourColor.LocalCrossAlternative

/-!
# Isolating a single directed circuit on the sphere

Start with any rational height that drops between two specified faces.
Choose a cut with those faces on opposite sides and inclusion-minimal
positive support inside the original one. Every oriented circuit inside
this support has to be the entire support. If the circuit itself does
not separate in the right direction, subtract its unit height first.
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

variable {a c : OrbitFace R} {T : Set R.D}

def downs (t : OrbitFace R → ℚ) : Set R.D :=
  {d | t (left R (R.alpha d)) < t (left R d)}

def level (u : OrbitFace R → ℚ) (l : ℚ) (i : OrbitFace R) : ℚ := yes (l < u i)

theorem slice (u : OrbitFace R → ℚ) (l : ℚ) :
    downs R (level R u l) ⊆ downs R u := by
  intro d
  simp only [downs,Set.mem_ofPred,level,yes]
  split_ifs <;> intro k <;> linarith

theorem unit (u : OrbitFace R → ℚ) (l : ℚ) (d : R.D) :
    d ∈ downs R (level R u l) ↔
      u (left R (R.alpha d)) ≤ l ∧ l < u (left R d) := by
  simp only [downs,Set.mem_ofPred,level,yes]
  rw [← not_lt]
  split_ifs with a b b <;> norm_num [a,b]

def Least (a c : OrbitFace R) (t : OrbitFace R → ℚ) :=
  t c < t a ∧ (∀ i, t i = 0 ∨ t i = 1) ∧
  ∀ r : OrbitFace R → ℚ, r c < r a → downs R r ⊆ downs R t → downs R t ⊆ downs R r

theorem least {u : OrbitFace R → ℚ} (h : u c < u a) :
    ∃ t, Least R a c t ∧ downs R t ⊆ downs R u := by
  let P (t : OrbitFace R → ℚ) := t c < t a ∧ downs R t ⊆ downs R u
  obtain ⟨v,⟨lt,sub⟩,minimal⟩ := exists_minimalFor_of_wellFoundedLT P (downs R)
    ⟨u,h,Set.Subset.rfl⟩
  let t := level R v (v c)
  have st : downs R t ⊆ downs R v := slice R v _
  have g : t c < t a := by simp [t,level,yes,lt]
  refine ⟨t,⟨g,?_,?_⟩,st.trans sub⟩
  · intro j
    simp only [t,level,yes]
    split <;> simp
  intro r k z
  exact st.trans (minimal (show P r from ⟨k,z.trans (st.trans sub)⟩) (z.trans st))

theorem difference_support {t r : OrbitFace R → ℚ}
    (ht : ∀ i, t i = 0 ∨ t i = 1) (hr : ∀ i, r i = 0 ∨ r i = 1)
    (sub : downs R r ⊆ downs R t) :
    downs R (t-r) = downs R t \ downs R r := by
  ext d
  have f := @sub d
  have g := @sub (R.alpha d)
  simp only [Set.mem_sdiff,downs,Set.mem_ofPred,Pi.sub_apply,R.alpha_involutive] at f g ⊢
  rcases ht (left R d) with e|e <;> rcases ht (left R (R.alpha d)) with j|j <;>
    rcases hr (left R d) with k|k <;> rcases hr (left R (R.alpha d)) with l|l <;>
    revert f g <;> norm_num [e,j,k,l]

theorem indivisible {t : OrbitFace R → ℚ} (min : Least R a c t)
    {r : OrbitFace R → ℚ} (on : m ∈ downs R r) (sub : downs R r ⊆ downs R t) :
    downs R t ⊆ downs R r := by
  let l := r (left R (R.alpha m))
  let v := level R r l
  have mv : m ∈ downs R v := (unit R r l m).mpr ⟨le_rfl,on⟩
  have z : downs R v ⊆ downs R t := (slice R r l).trans sub
  by_cases h : v c < v a
  · exact (min.2.2 _ h z).trans (slice R r l)
  have hv : ∀ i, v i = 0 ∨ v i = 1 := by
    intro i
    simp only [v,level,yes]
    split <;> simp
  have k : (t-v) c < (t-v) a := by
    simp only [Pi.sub_apply]
    linarith [min.1]
  have eq := difference_support R min.2.1 hv z
  have all := min.2.2 _ k (by rw [eq]; exact Set.sdiff_subset)
  rw [eq] at all
  exact False.elim ((all (z mv)).2 mv)

end
end FourColor.Augment.Local.Sign.Net.Crossing
