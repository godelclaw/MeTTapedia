import MettapediaFourColor.FanHoleParity

/-!
# Independent centres retain their actual stars

Filling one hole leaves the degree, incident darts and cyclic neighbour
order of a nonadjacent centre unchanged. The claim concerns actual darts
and complete vertex labels; boundary overlap between different holes is
allowed.
-/

namespace FourColor.FanHoleStar

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianDartGeometry

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {n : ℕ} [NeZero n]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (arity : degree R (R.vertOf d) = n) (allowed : n = 5 ∨ n = 6)
  (boundary : Function.Injective (neighbour (n := n) R d))

omit geometry arity allowed boundary in
theorem neighbour_adjacent (i : Fin n) :
    (rotationPrimalGraph R).Adj (R.vertOf d) (neighbour R d i) :=
  ⟨spoke R d i,spoke_source R d i,rfl⟩

include geometry arity allowed

theorem chart_source_local (p : Position n) :
    R.vertOf (chart R d p) = R.vertOf d ∨
      (rotationPrimalGraph R).Adj (R.vertOf d) (R.vertOf (chart R d p)) := by
  obtain ⟨a,i⟩ := p
  fin_cases a
  · exact Or.inl (spoke_source R d i)
  · exact Or.inr (neighbour_adjacent R d i)
  · change _ ∨ (rotationPrimalGraph R).Adj (R.vertOf d)
      (R.vertOf (R.rho (reverse R d i)))
    rw [R.vert_rho]
    exact Or.inr (neighbour_adjacent R d i)
  · change _ ∨ (rotationPrimalGraph R).Adj (R.vertOf d) (R.vertOf (back R d i))
    rw [back_source R d geometry arity allowed]
    exact Or.inr (neighbour_adjacent R d (i-1))

variable (v : FillVertex R d)
  (separate : ¬ (rotationPrimalGraph R).Adj (R.vertOf d) v.val)

include separate

theorem unaffected_outside (x : R.D) (source : R.vertOf x = v.val) :
    x ∉ Set.range (chart (n := n) R d) := by
  rintro ⟨p,value⟩
  have local_source := chart_source_local R d geometry arity allowed p
  rw [value,source] at local_source
  exact local_source.elim v.property separate

theorem unaffected_keep (x : R.D) (source : R.vertOf x = v.val) : keep (n := n) R d x := by
  intro missing
  obtain ⟨p,_,value⟩ := Finset.mem_image.mp missing
  exact unaffected_outside R d geometry arity allowed v separate x source ⟨p,value⟩

def unaffectedDart (x : R.D) (source : R.vertOf x = v.val) : FillDart (n := n) R d :=
  ⟨x,unaffected_keep R d geometry arity allowed v separate x source⟩

include boundary

theorem unaffected_rotation (x : FillDart (n := n) R d) (source : R.vertOf x.val = v.val) :
    (rotationPerm R d geometry arity allowed boundary x).val = R.rho x.val := by
  apply (external_step R d geometry arity allowed boundary x ?_).2
  intro p _ same
  exact unaffected_outside R d geometry arity allowed v separate x.val source ⟨p,same.symm⟩

omit geometry arity allowed boundary separate in
theorem source_pow (x : R.D) (k : ℕ) : R.vertOf ((R.rho ^ k) x) = R.vertOf x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',Perm.mul_apply,R.vert_rho,ih]

theorem unaffected_pow (x : R.D) (source : R.vertOf x = v.val) (k : ℕ) :
    (((filled R d geometry arity allowed boundary).rho ^ k)
      (unaffectedDart R d geometry arity allowed v separate x source)).val = (R.rho ^ k) x := by
  change ((rotationPerm R d geometry arity allowed boundary ^ k)
    (unaffectedDart R d geometry arity allowed v separate x source)).val = _
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',Perm.mul_apply,
      unaffected_rotation R d geometry arity allowed boundary v separate _ (by
        rw [ih,source_pow,source]),ih,pow_succ',Perm.mul_apply]

theorem unaffected_degree :
    degree (filled R d geometry arity allowed boundary) v = degree R v.val := by
  have never (i : Fin n) : neighbour R d i ≠ v.val := by
    intro same
    exact separate (same ▸ neighbour_adjacent R d i)
  have balance := degree_balance R d geometry arity allowed boundary v
  simp only [never,ite_false] at balance
  omega

theorem unaffected_target (x : R.D) (source : R.vertOf x = v.val) :
    R.vertOf (R.alpha x) ≠ R.vertOf d := by
  intro same
  exact separate (show (rotationPrimalGraph R).Adj (R.vertOf d) v.val from
    (show (rotationPrimalGraph R).Adj v.val (R.vertOf d) from ⟨x,source,same⟩).symm)

theorem unaffected_neighbour {m : ℕ} [NeZero m]
    (x : R.D) (source : R.vertOf x = v.val) (i : Fin m) :
    (neighbour (filled R d geometry arity allowed boundary)
      (unaffectedDart R d geometry arity allowed v separate x source) i).val = neighbour R x i := by
  change label (n := n) R d (R.vertOf (R.alpha
    ((((filled R d geometry arity allowed boundary).rho ^ i.val)
      (unaffectedDart R d geometry arity allowed v separate x source)).val))) = _
  rw [unaffected_pow]
  exact label_retained R d
    ⟨_,unaffected_target R d geometry arity allowed boundary v separate _
      ((source_pow R _ i.val).trans source)⟩

theorem unaffected_boundary {m : ℕ} [NeZero m]
    (x : R.D) (source : R.vertOf x = v.val)
    (distinct : Function.Injective (neighbour (n := m) R x)) :
    Function.Injective (neighbour (n := m) (filled R d geometry arity allowed boundary)
      (unaffectedDart R d geometry arity allowed v separate x source)) := by
  intro i j same
  apply distinct
  have values := congrArg Subtype.val same
  simpa only [unaffected_neighbour R d geometry arity allowed boundary v separate x source] using values

end
end FourColor.FanHoleStar
