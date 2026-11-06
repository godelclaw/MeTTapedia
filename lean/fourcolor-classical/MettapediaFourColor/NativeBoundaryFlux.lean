import MettapediaFourColor.EulerianDartGeometry
import MettapediaFourColor.TriangularColourFlux

/-!
# Integer flux on literal native face boundaries

A union of triangular faces has zero total displacement on its oriented
boundary. Internal darts cancel against their actual edge reversals. The
selected region may branch, have several boundary components, or repeat a
boundary vertex; no simple-boundary or rectangular-coordinate assumption
is used. Both hue and colour must be proper on its selected faces.

This is a necessary compatibility law, not an extension theorem.
-/
namespace FourColor.NativeBoundaryFlux
open Mettapedia.GraphTheory.FourColor TriangularColourFlux
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

def edgeFlux (h : V → Hue) (c : V → Colour) (d : R.D) : Displacement :=
  delta (h (R.vertOf d)) (h (R.vertOf (R.alpha d)))
    (c (R.vertOf d)) (c (R.vertOf (R.alpha d)))

def boundary (selected : R.D → Prop) : Finset R.D :=
  Finset.univ.filter fun d => selected d ∧ ¬selected (R.alpha d)

theorem target (d : R.D) : R.vertOf (R.phi d) = R.vertOf (R.alpha d) :=
  R.vert_rho _

theorem reversed (h : V → Hue) (c : V → Colour) (d : R.D)
    (hue : h (R.vertOf d) ≠ h (R.vertOf (R.alpha d)))
    (colour : c (R.vertOf d) ≠ c (R.vertOf (R.alpha d))) :
    edgeFlux R h c (R.alpha d) = -edgeFlux R h c d := by
  simpa only [edgeFlux,R.alpha_involutive] using
    TriangularColourFlux.reversed _ _ _ _ hue colour

private theorem sum_triangle_zero {D : Type*} [Fintype D] (p : Equiv.Perm D)
    (q : D → Displacement) (triangles : ∀ d, q d + q (p d) + q (p (p d)) = 0) :
    ∑ d, q d = 0 := by
  have total : (∑ d, (q d + q (p d) + q (p (p d)))) = 0 := by
    simp only [triangles,Finset.sum_const_zero]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    Equiv.sum_comp p q,Equiv.sum_comp p (fun d => q (p d)),Equiv.sum_comp p q] at total
  apply Prod.ext
  · have first := congrArg Prod.fst total
    simp only [Prod.fst_add,Prod.fst_zero] at first ⊢
    omega
  · have second := congrArg Prod.snd total
    simp only [Prod.snd_add,Prod.snd_zero] at second ⊢
    omega

private theorem sum_reverse_zero {D : Type*} [Fintype D] (p : Equiv.Perm D)
    (q : D → Displacement) (reverse : ∀ d, q (p d) = -q d) : ∑ d, q d = 0 := by
  have total := Equiv.sum_comp p q
  simp only [reverse,Finset.sum_neg_distrib] at total
  apply Prod.ext
  · have first := congrArg Prod.fst total
    simp only [Prod.fst_neg,Prod.fst_zero] at first ⊢
    omega
  · have second := congrArg Prod.snd total
    simp only [Prod.snd_neg,Prod.snd_zero] at second ⊢
    omega

/-- Discrete Stokes cancellation on actual face and edge permutations.
The same hue and colouring are used at every occurrence of each vertex. -/
theorem balance (geometry : EulerianSphere.Geometry R) (selected : R.D → Prop)
    (faces : ∀ d, selected (R.phi d) ↔ selected d)
    (h : V → Hue) (c : V → Colour)
    (hue : ∀ d, selected d → h (R.vertOf d) ≠ h (R.vertOf (R.alpha d)))
    (colour : ∀ d, selected d → c (R.vertOf d) ≠ c (R.vertOf (R.alpha d))) :
    ∑ d ∈ boundary R selected, edgeFlux R h c d = 0 := by
  let whole := fun d => if selected d then edgeFlux R h c d else 0
  have all_faces : ∑ d, whole d = 0 := by
    apply sum_triangle_zero R.phi whole
    intro d
    by_cases member : selected d
    · have one := (faces d).mpr member
      have two := (faces (R.phi d)).mpr one
      have cycle := EulerianDartGeometry.triangular R geometry d
      have ht := TriangularColourFlux.triangle
        (h (R.vertOf d)) (h (R.vertOf (R.phi d))) (h (R.vertOf (R.phi (R.phi d))))
        (c (R.vertOf d)) (c (R.vertOf (R.phi d))) (c (R.vertOf (R.phi (R.phi d))))
        (by simpa only [target] using hue d member)
        (by simpa only [target] using hue (R.phi d) one)
        (by simpa only [← target R,cycle] using hue (R.phi (R.phi d)) two)
        (by simpa only [target] using colour d member)
        (by simpa only [target] using colour (R.phi d) one)
        (by simpa only [← target R,cycle] using colour (R.phi (R.phi d)) two)
      simpa only [whole,ite_eq_left member,ite_eq_left one,ite_eq_left two,edgeFlux,
        ← target R,cycle] using ht
    · have one : ¬selected (R.phi d) := fun yes => member ((faces d).mp yes)
      have two : ¬selected (R.phi (R.phi d)) := fun yes => one ((faces _).mp yes)
      simp only [whole,ite_eq_right member,ite_eq_right one,ite_eq_right two,add_zero]
  let inside := fun d => if selected d ∧ selected (R.alpha d) then edgeFlux R h c d else 0
  have all_inside : ∑ d, inside d = 0 := by
    apply sum_reverse_zero R.alpha inside
    intro d
    by_cases both : selected d ∧ selected (R.alpha d)
    · have back : selected (R.alpha d) ∧ selected (R.alpha (R.alpha d)) := by
        simpa only [R.alpha_involutive] using both.symm
      simpa only [inside,ite_eq_left both,ite_eq_left back] using
        reversed R h c d (hue d both.1) (colour d both.1)
    · have back : ¬(selected (R.alpha d) ∧ selected (R.alpha (R.alpha d))) := by
        simpa only [R.alpha_involutive,and_comm] using both
      simp [inside,both,back]
  have separated (d : R.D) :
      (if selected d ∧ ¬selected (R.alpha d) then edgeFlux R h c d else 0) =
        whole d - inside d := by
    by_cases a : selected d <;> by_cases b : selected (R.alpha d) <;> simp [whole,inside,a,b]
  simp only [boundary,Finset.sum_filter]
  simp_rw [separated]
  rw [Finset.sum_sub_distrib,all_faces,all_inside,sub_self]

/-- A nonzero boundary value obstructs every complete colouring agreeing
on that literal boundary. Recolouring only the interior cannot remove it. -/
theorem no_extension (geometry : EulerianSphere.Geometry R) (selected : R.D → Prop)
    (faces : ∀ d, selected (R.phi d) ↔ selected d)
    (h : V → Hue) (b : V → Colour)
    (hue : ∀ d, selected d → h (R.vertOf d) ≠ h (R.vertOf (R.alpha d)))
    (nonzero : (∑ d ∈ boundary R selected, edgeFlux R h b d) ≠ 0) :
    ¬∃ c : V → Colour,
      (∀ d, selected d → c (R.vertOf d) ≠ c (R.vertOf (R.alpha d))) ∧
      (∀ d ∈ boundary R selected,
        c (R.vertOf d) = b (R.vertOf d) ∧
        c (R.vertOf (R.alpha d)) = b (R.vertOf (R.alpha d))) := by
  rintro ⟨c,proper,agrees⟩
  apply nonzero
  rw [← balance R geometry selected faces h c hue proper]
  apply Finset.sum_congr rfl
  intro d member
  simp only [edgeFlux,(agrees d member).1,(agrees d member).2]

end
end FourColor.NativeBoundaryFlux
