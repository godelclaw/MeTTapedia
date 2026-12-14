import MettapediaFourColor.CylinderSignSeed
import MettapediaFourColor.HeawoodAssembly
import MettapediaFourColor.CylinderSimplicity
import MettapediaFourColor.FiniteAntiprism

/-!
# Paired horizontal seams on capped triangular cylinders

A two-column block and a three-column block supply signs on one
band. Each additional band reverses the shared signs and moves the
remaining tip one column. The local sign equations are checked at
the actual stars, including both poles. Both dimensions can grow.
-/
namespace FourColor.CylinderHeawood

open Mettapedia.GraphTheory.FourColor GoertzelV24FaceDualConnectedness
open CylinderDarts SphericalTurns
open CylinderSignSeed (Seed layer advance)
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {I : Type*} [Fintype I] (k : ℕ) {c : Equiv.Perm I}
  (p : Seed c)

def sign (d : Dart k I) : K :=
  match d.1.1 with
  | .inl false => p.C d.2
  | .inl true => (layer p k).D d.2
  | .inr (false,r) => (layer p r.val).A d.2
  | .inr (true,r) => (layer p r.val).B d.2

/-- Each lower triangle except at the last band pairs with the
upper triangle in the next band along its edge at position one. -/
theorem seam (r : Band k) (h : r.val ≠ k) (i : I) :
    flip k c ((.inr (true,r),1),i) = ((.inr (false,CylinderDarts.next r h),0),i) ∧
    sign k p ((.inr (true,r),1),i) +
      sign k p ((.inr (false,CylinderDarts.next r h),0),i) = 0 := by
  simp [CylinderDarts.flip,h,sign,CylinderDarts.next,layer,advance]

theorem nonzero (d : Dart k I) : sign k p d ≠ 0 := by
  rcases d with ⟨⟨b,a⟩,i⟩
  rcases b with (_|_) | ⟨(_|_),r⟩
  · exact (p.nz i).1
  · exact ((layer p k).nz i).2.2.2
  · exact ((layer p r.val).nz i).2.1
  · exact ((layer p r.val).nz i).2.2.1

variable [DecidableEq I] (root : I) (noFixed : ∀ i, c i ≠ i)
local notation "R" => system k c root noFixed

private theorem star {n : ℕ} (v : Vertex k I) (f : Fin n → Dart k I)
    (inj : Function.Injective f) (all : ∀ d, source k c d = v ↔ ∃ j, f j = d) :
    (∑ d ∈ (R).dartsAt v, sign k p d) = ∑ j, sign k p (f j) := by
  have eq : (R).dartsAt v = Finset.univ.map ⟨f,inj⟩ := by
    ext d
    change (d ∈ Finset.univ.filter (fun d => source k c d = v)) ↔ _
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    exact all d
  rw [eq,Finset.sum_map]
  rfl

theorem top (i : I) : ∑ d ∈ (R).dartsAt (.inl (0,i)), sign k p d = 0 := by
  rw [star k p root noFixed _ _ (topStar_injective k c i) (top_source_iff k c i)]
  have eq := p.top (c.symm i)
  rw [c.apply_symm_apply] at eq
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, topStar,sign,add_zero]
  change p.C (c.symm i) + (p.C i + (p.A i + (p.B (c.symm i) + p.A (c.symm i)))) = 0
  exact Eq.trans (by abel) eq

theorem bottom (i : I) :
    ∑ d ∈ (R).dartsAt (.inl (Fin.last (k+1),i)), sign k p d = 0 := by
  rw [star k p root noFixed _ _ (bottomStar_injective k c i) (bottom_source_iff k c i)]
  have eq := (layer p k).bottom (c.symm i)
  rw [c.apply_symm_apply] at eq
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero,bottomStar,sign,add_zero]
  let q := layer p k
  change q.D i + (q.D (c.symm i) + (q.B (c.symm i) + (q.A i + q.B i))) = 0
  dsimp only [q]
  exact Eq.trans (by abel) eq

theorem interior (r : Band k) (positive : r.val ≠ 0) (i : I) :
    ∑ d ∈ (R).dartsAt (.inl (lower r,i)), sign k p d = 0 := by
  rw [star k p root noFixed _ _ (innerStar_injective k c r positive i)
    (inner_source_iff k c r positive i)]
  have eq := CylinderSignSeed.cancel (layer p (previous r positive).val) (c.symm i)
  rw [c.apply_symm_apply] at eq
  have move : layer p r.val = advance (layer p (previous r positive).val) := by
    rw [← show (previous r positive).val+1 = r.val from Nat.sub_add_cancel (by omega)]
    rfl
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero,innerStar,sign,add_zero]
  let q := layer p (previous r positive).val
  change (layer p r.val).A i + ((layer p r.val).B (c.symm i) + ((layer p r.val).A (c.symm i) +
    (q.B (c.symm i) + (q.A i + q.B i)))) = 0
  rw [move,← add_assoc,← add_assoc,← add_assoc,← add_assoc]
  exact eq

theorem signing : Signing (R) (sign k p) := by
  refine ⟨nonzero k p,?_,?_⟩
  · intro d
    rw [native_face]
    rfl
  rintro (⟨r,i⟩|pole)
  · by_cases zero : r = 0
    · subst r; exact top k p root noFixed i
    by_cases last : r = Fin.last (k+1)
    · subst r; exact bottom k p root noFixed i
    have le := r.isLt
    have ne : r.val ≠ k+1 := fun e => last (Fin.ext e)
    let s : Band k := ⟨r.val,by omega⟩
    exact interior k p root noFixed s (fun h => zero (Fin.ext h)) i
  · rw [pole_darts,Finset.sum_map]
    cases pole
    · exact p.north
    · exact (layer p k).south

def sphere (n : ℕ) := system k (FiniteAntiprism.cycle n) 0 (FiniteAntiprism.no_fixed n)

/-- Both width n+5 and height k+1 are unrestricted. -/
theorem supplied (n : ℕ) :
    Nonempty ((rotationPrimalGraph (sphere k n)).Coloring Color) := by
  let seed : Seed (FiniteAntiprism.cycle n) := CylinderSignSeed.start (n+3)
  have signed := signing k seed 0 (FiniteAntiprism.no_fixed n)
  have geo := geometry k _ 0 (FiniteAntiprism.no_fixed n) (FiniteAntiprism.cyclic n)
  have simpEdges := simple k _ 0 (FiniteAntiprism.no_fixed n) (FiniteAntiprism.no_two n)
  obtain ⟨_,_,C,_⟩ := HeawoodAssembly.assemble _ geo simpEdges signed
  exact ⟨C⟩

end
end FourColor.CylinderHeawood
