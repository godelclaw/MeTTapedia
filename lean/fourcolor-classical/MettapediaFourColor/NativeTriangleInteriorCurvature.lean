import MettapediaFourColor.NativeSimpleMoves

/-!
# Interior curvature retained by a triangular cap

In a simple triangular sphere with more than four vertices, adjacent
vertices cannot both have degree three. Consequently a triangular
boundary has degree sum at least eleven when the cap has minimum degree
three. If all its other degrees are five or six, Euler's identity forces
at least five degree-five vertices strictly inside the cap.

These are constraints on actual cap geometry. Existence of a separating
triangle and closure of a colouring induction are separate obligations.
-/
namespace FourColor.NativeTriangleInteriorCurvature

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere EulerianDartGeometry NativeSimpleCore
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geometry : Geometry R) (simple : Simple R)

include geometry simple in
theorem two_is_small (d : R.D) (two : degree R (R.vertOf d) = 2) :
    Fintype.card V ≤ 3 := by
  by_contra absent
  have large : 3 < Fintype.card V := by omega
  have nextTwo : degree R (R.vertOf (R.rho d)) = 2 := by rwa [R.vert_rho]
  have first := EulerianTwoStar.outer_edge_target R d geometry two
  have second := EulerianTwoStar.outer_edge_target R (R.rho d) geometry nextTwo
  rw [two_period R geometry d two] at second
  have equal : R.rho (R.alpha d) = R.alpha (R.rho (R.alpha (R.rho d))) := by
    apply simple
    · simpa only [R.vert_rho] using second.symm
    · simpa only [R.alpha_involutive,R.vert_rho] using first
  exact nonbase_rim_distinct R geometry d two large equal

include geometry simple in
theorem adjacent_threes_are_small (d : R.D)
    (first : degree R (R.vertOf d) = 3)
    (second : degree R (R.vertOf (R.alpha d)) = 3) :
    Fintype.card V ≤ 4 := by
  let S := NativeThreeStar.reduced R d geometry first
  let v := NativeThreeStar.project R d geometry first (R.vertOf (R.alpha d))
  have away : R.vertOf (R.alpha d) ≠ R.vertOf d := (R.no_self_loops d).symm
  have value : v.val = R.vertOf (R.alpha d) :=
    NativeThreeStar.project_value R d geometry first _ away
  have loss := NativeThreeStar.degree_loss R d geometry first v
  have near : (rotationPrimalGraph R).Adj (R.vertOf d) (R.vertOf (R.alpha d)) :=
    ⟨d,rfl,rfl⟩
  rw [value,ite_eq_left near,second] at loss
  change degree S v + 1 = 3 at loss
  have two : degree S v = 2 := by omega
  obtain ⟨e,source⟩ := EulerianSphere.vertex_surjective S
    (NativeThreeStar.sphere_reduced R d geometry first) v
  have faithful : Simple S := NativeSimpleMoves.three_core R geometry d first
    (away_of_simple R (R.vertOf d) simple)
  have bound := two_is_small S (NativeThreeStar.sphere_reduced R d geometry first)
    faithful e (by rw [source]; exact two)
  have count := NativeThreeStar.vertex_count R d geometry first
  change Fintype.card (EulerianDartDeletion.Vertex R (NativeThreeStar.keep R d)) ≤ 3 at bound
  omega

include geometry simple in
theorem boundary_degree_lower (large : 4 < Fintype.card V)
    (minimum : ∀ v, 3 ≤ degree R v) (a b c : V)
    (ab : (rotationPrimalGraph R).Adj a b)
    (ac : (rotationPrimalGraph R).Adj a c)
    (bc : (rotationPrimalGraph R).Adj b c) :
    11 ≤ degree R a + degree R b + degree R c := by
  have notBoth (u v : V) (edge : (rotationPrimalGraph R).Adj u v)
      (three : degree R u = 3) : degree R v ≠ 3 := by
    intro other
    obtain ⟨d,source,target⟩ := edge
    have bound := adjacent_threes_are_small R geometry simple d
      (by rw [source]; exact three) (by rw [target]; exact other)
    omega
  have la := minimum a
  have lb := minimum b
  have lc := minimum c
  by_cases first : degree R a = 3
  · have nb := notBoth a b ab first
    have nc := notBoth a c ac first
    omega
  · by_cases second : degree R b = 3
    · have nc := notBoth b c bc second
      omega
    · omega

def interiorFives (a b c : V) : Finset V :=
  Finset.univ.filter (fun v => v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ degree R v = 5)

include geometry in
theorem exact_curvature (a b c : V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (degrees : ∀ v, v ≠ a → v ≠ b → v ≠ c → degree R v = 5 ∨ degree R v = 6) :
    (interiorFives R a b c).card + 6 = degree R a + degree R b + degree R c := by
  have terms (v : V) : (6 - (degree R v : ℤ)) =
      (if v = a then 6 - (degree R a : ℤ) else 0) +
      (if v = b then 6 - (degree R b : ℤ) else 0) +
      (if v = c then 6 - (degree R c : ℤ) else 0) +
      (if v ∈ interiorFives R a b c then (1 : ℤ) else 0) := by
    by_cases ha : v = a
    · subst v
      simp [interiorFives,ab,ac]
    · by_cases hb : v = b
      · subst v
        simp [interiorFives,ab.symm,bc]
      · by_cases hc : v = c
        · subst v
          simp [interiorFives,ac.symm,bc.symm]
        · rcases degrees v ha hb hc with h | h <;>
            norm_num [interiorFives,ha,hb,hc,h]
  have balance := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl (fun v _ => terms v)
  rw [curvature R geometry] at balance
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at balance
  have count : (∑ v : V, if v ∈ interiorFives R a b c then (1 : ℤ) else 0) =
      ((interiorFives R a b c).card : ℤ) := by simp
  rw [count] at balance
  omega

include geometry simple in
theorem five_inside (large : 4 < Fintype.card V) (minimum : ∀ v, 3 ≤ degree R v)
    (a b c : V) (ab : (rotationPrimalGraph R).Adj a b)
    (ac : (rotationPrimalGraph R).Adj a c) (bc : (rotationPrimalGraph R).Adj b c)
    (degrees : ∀ v, v ≠ a → v ≠ b → v ≠ c → degree R v = 5 ∨ degree R v = 6) :
    5 ≤ (interiorFives R a b c).card := by
  have lower := boundary_degree_lower R geometry simple large minimum a b c ab ac bc
  have exactCount := exact_curvature R geometry a b c ab.ne ac.ne bc.ne degrees
  omega

theorem odd_bound (a b c : V)
    (degrees : ∀ v, v ≠ a → v ≠ b → v ≠ c → degree R v = 5 ∨ degree R v = 6) :
    (NativeCoreParity.oddOutside R a).card ≤ (interiorFives R a b c).card + 2 := by
  have subset : NativeCoreParity.oddOutside R a ⊆ interiorFives R a b c ∪ {b,c} := by
    intro v member
    obtain ⟨away,odd⟩ := (Finset.mem_filter.mp member).2
    by_cases first : v = b
    · exact Finset.mem_union_right _ (by simp [first])
    · by_cases second : v = c
      · exact Finset.mem_union_right _ (by simp [second])
      · have five : degree R v = 5 := by
          rcases degrees v away first second with h | h
          · exact h
          · rw [h] at odd
            exact (by decide : ¬ Odd 6) odd |>.elim
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,away,first,second,five⟩)
  exact (Finset.card_le_card subset).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _))

variable {W F : Type*} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
  (S : RotationSystem W F) (otherGeometry : Geometry S) (otherSimple : Simple S)

include geometry simple otherGeometry otherSimple in
theorem paired_budgets
    (large : 4 < Fintype.card V) (minimum : ∀ v, 3 ≤ degree R v)
    (a b c : V) (ab : (rotationPrimalGraph R).Adj a b)
    (ac : (rotationPrimalGraph R).Adj a c) (bc : (rotationPrimalGraph R).Adj b c)
    (degrees : ∀ v, v ≠ a → v ≠ b → v ≠ c → degree R v = 5 ∨ degree R v = 6)
    (otherLarge : 4 < Fintype.card W) (otherMinimum : ∀ v, 3 ≤ degree S v)
    (x y z : W) (xy : (rotationPrimalGraph S).Adj x y)
    (xz : (rotationPrimalGraph S).Adj x z) (yz : (rotationPrimalGraph S).Adj y z)
    (otherDegrees : ∀ v, v ≠ x → v ≠ y → v ≠ z → degree S v = 5 ∨ degree S v = 6)
    (joint : (interiorFives R a b c).card + (interiorFives S x y z).card ≤ 15) :
    (NativeCoreParity.oddOutside R a).card ≤ 12 ∧
      (NativeCoreParity.oddOutside S x).card ≤ 12 := by
  have left := five_inside R geometry simple large minimum a b c ab ac bc degrees
  have right := five_inside S otherGeometry otherSimple otherLarge otherMinimum
    x y z xy xz yz otherDegrees
  have first := odd_bound R a b c degrees
  have second := odd_bound S x y z otherDegrees
  omega

end
end FourColor.NativeTriangleInteriorCurvature
