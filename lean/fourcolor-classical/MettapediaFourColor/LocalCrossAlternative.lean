import MettapediaFourColor.LocalCrossCurrent

/-!
# A path between the faces or an oppositely directed bypass

If both searches fail, their reachable regions meet with negative
intersection number. The sum must vanish since both are cuts. To
exclude two simultaneous successes, integrate the vertex walk on the
sphere and read its height along the face walk.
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
def term (p : V → ℚ) (q : OrbitFace R → ℚ) (d : R.D) :=
  (p (R.vertOf d) - p (R.vertOf (R.alpha d))) * (q (left R d) - q (left R (R.alpha d)))

theorem cancel (p : V → ℚ) (q : OrbitFace R → ℚ) : ∑ d, term R p q d = 0 := by
  let a := fun d => p (R.vertOf d) * (q (left R d) - q (left R (R.alpha d)))
  have zero : ∑ d, a d = 0 := by
    have h := difference R (Sum.elim p (fun _ => 0)) q
    change (∑ d, (0 - p (R.vertOf d)) * (q (left R d) - q (left R (R.alpha d)))) = 0 at h
    simpa only [zero_sub,neg_mul,sum_neg_distrib,neg_eq_zero,a] using h
  have eq (d) : term R p q d = a d + a (R.alpha d) := by
    simp only [term,a,R.alpha_involutive]
    ring
  simp_rw [eq,sum_add_distrib,Equiv.sum_comp R.alpha a,zero,add_zero]

def yes (p : Prop) : ℚ := if p then 1 else 0

def fromV := Relation.ReflTransGen (Step R m b) (R.vertOf (R.alpha m))
def fromF := Relation.ReflTransGen (Seek R m b) (left R m)

theorem no_junction (h : ¬ Around R m b) (f : ¬ Across R m b) (d : R.D)
    (u : fromV R m b (R.vertOf d)) (v : fromF R m b (left R d)) :
    fromV R m b (R.vertOf (R.alpha d)) ∨ fromF R m b (left R (R.alpha d)) := by
  have off : Away R m d := by
    constructor
    · rintro rfl
      exact h u
    rintro rfl
    exact f v
  by_cases a : b d
  · right
    exact Relation.ReflTransGen.tail v ⟨d,off,a,rfl,rfl⟩
  left
  exact Relation.ReflTransGen.tail u ⟨d,off,a,rfl,rfl⟩

theorem one : Around R m b ∨ Across R m b := by
  by_contra! h
  let p := yes ∘ fromV R m b
  let q := yes ∘ fromF R m b
  have neg (d) : term R p q d ≤ 0 := by
    have a := no_junction R m b h.1 h.2 d
    have c := no_junction R m b h.1 h.2 (R.alpha d)
    rw [R.alpha_involutive] at c
    simp only [term,p,q,Function.comp_apply,yes]
    split_ifs <;> first | norm_num; done | tauto
  have hit : term R p q m < 0 := by
    have hx : ¬fromV R m b (R.vertOf m) := h.1
    have hy : ¬fromF R m b (left R (R.alpha m)) := h.2
    have tx : fromV R m b (R.vertOf (R.alpha m)) := .refl
    have ty : fromF R m b (left R m) := .refl
    norm_num [term,p,q,yes,hx,hy,tx,ty]
  have lt := Finset.sum_neg' (s := univ) (f := term R p q)
    (fun i _ => neg i) ⟨m,mem_univ _,hit⟩
  exact lt.ne (cancel R p q)

include sph in
theorem exclusive (a : Around R m b) (f : Across R m b) : False := by
  obtain ⟨q,eq,le⟩ := height R sph m b a
  have chain {i j} (h : Relation.ReflTransGen (Seek R m b) i j) : q i ≤ q j := by
    induction h with
    | refl => exact le_rfl
    | tail _ step ih =>
      obtain ⟨d,o,k,rfl,rfl⟩ := step
      exact ih.trans (le d o k)
  have := chain f
  linarith

include sph in
theorem bypass_iff : Around R m b ↔ ¬ Across R m b :=
  ⟨exclusive R sph m b,fun h => (one R m b).resolve_right h⟩

end
end FourColor.Augment.Local.Sign.Net.Crossing
