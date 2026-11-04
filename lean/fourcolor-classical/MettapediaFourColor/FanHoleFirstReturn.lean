import MettapediaFourColor.FanHoleNative
import MettapediaFourColor.FanHoleReturnPattern
import MettapediaFourColor.PermutationCycleJoin

/-!
# Actual vertex rotation after fan filling

The root edge joins the hub and root cycles. The filled rotation is exactly
first return of this joined permutation on the retained original darts.
In particular, vertex labels do not hide disconnected rotation cycles.
-/

namespace FourColor.FanHoleStar

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open EulerianSphere EulerianDartGeometry PermutationFirstReturnRestriction
open GoertzelV24OrderedCutFaceReturnProfile

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {n : ℕ} [NeZero n]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (arity : degree R (R.vertOf d) = n) (allowed : n = 5 ∨ n = 6)
  (boundary : Function.Injective (neighbour (n := n) R d))

def joined : Perm R.D :=
  R.rho * joinFlip.viaEmbedding (chartEmbedding R d geometry arity allowed boundary)

include geometry arity allowed

theorem rho_chart (p : Position n) (inner : p.1 ≠ 2) :
    R.rho (chart R d p) = chart R d (rotatePosition p) := by
  obtain ⟨a,i⟩ := p
  fin_cases a
  · exact rotate R d geometry arity allowed i
  · rfl
  · exact False.elim (inner rfl)
  · exact rotate_back R d geometry arity allowed i

include boundary

theorem joined_chart (p : Position n) (inner : p.1 ≠ 2) :
    joined R d geometry arity allowed boundary (chart R d p) = chart R d (localStep p) := by
  change R.rho (joinFlip.viaEmbedding (chartEmbedding R d geometry arity allowed boundary)
    (chart R d p)) = _
  rw [show joinFlip.viaEmbedding (chartEmbedding R d geometry arity allowed boundary)
      (chart R d p) = chart R d (joinFlip p) from Perm.viaEmbedding_apply _ _ p]
  exact rho_chart R d geometry arity allowed _ ((returnFacts allowed).1 p inner)

theorem joined_pow_chart (p : Position n) (k : ℕ)
    (internal : ∀ j < k, ((localStep^[j]) p).1 ≠ 2) :
    (joined R d geometry arity allowed boundary ^ k) (chart R d p) =
      chart R d ((localStep^[k]) p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',Perm.mul_apply,ih (fun j hj => internal j (by omega)),
      joined_chart R d geometry arity allowed boundary _ (internal k (by omega))]
    rw [Function.iterate_succ_apply']

/-- External darts and rim darts have unchanged immediate successors. -/
theorem swap_rho_fixed (x : R.D)
    (outside : ∀ p : Position n, p.1 ≠ 2 → x ≠ chart R d p) :
    surgerySwap R d geometry arity allowed boundary (R.rho x) = R.rho x := by
  by_cases hit : R.rho x ∈ Set.range (chart (n := n) R d)
  · obtain ⟨p,value⟩ := hit
    by_cases fixed : faceSwap p = p
    · rw [← value,surgerySwap_chart,fixed]
    · have pre := (returnFacts allowed).2.2.1 p fixed
      have previous : R.rho (chart R d (swapPredecessor p)) = R.rho x := by
        rw [rho_chart R d geometry arity allowed _ pre.1,pre.2,value]
      exact False.elim (outside _ pre.1 (R.rho.injective previous).symm)
  · exact Perm.viaEmbedding_apply_of_notMem _ _ _ hit

theorem external_step (x : FillDart (n := n) R d)
    (outside : ∀ p : Position n, p.1 ≠ 2 → x.val ≠ chart R d p) :
    joined R d geometry arity allowed boundary x.val = R.rho x.val ∧
      (rotationPerm R d geometry arity allowed boundary x).val = R.rho x.val := by
  have join_fixed : joinFlip.viaEmbedding
      (chartEmbedding R d geometry arity allowed boundary) x.val = x.val := by
    by_cases hit : x.val ∈ Set.range (chart (n := n) R d)
    · obtain ⟨p,value⟩ := hit
      have rim : p.1 = 2 := by by_contra h; exact outside p h value.symm
      rw [← value]
      exact (Perm.viaEmbedding_apply _ _ p).trans
        (congrArg (chart R d) ((returnFacts allowed).2.1 p rim).1)
    · exact Perm.viaEmbedding_apply_of_notMem _ _ _ hit
  have alpha_fixed : surgerySwap R d geometry arity allowed boundary (R.alpha x.val) =
      R.alpha x.val := by
    by_cases hit : x.val ∈ Set.range (chart (n := n) R d)
    · obtain ⟨p,value⟩ := hit
      have rim : p.1 = 2 := by by_contra h; exact outside p h value.symm
      rw [← value,alpha_chart,surgerySwap_chart,(returnFacts allowed).2.1 p rim |>.2]
    · have away : R.alpha x.val ∉ Set.range (chart (n := n) R d) := by
        rintro ⟨p,value⟩
        apply hit
        refine ⟨reversePosition p,?_⟩
        rw [← alpha_chart,value,R.alpha_involutive]
      exact Perm.viaEmbedding_apply_of_notMem _ _ _ away
  constructor
  · change R.rho (joinFlip.viaEmbedding
      (chartEmbedding R d geometry arity allowed boundary) x.val) = _
    rw [join_fixed]
  · change surgerySwap R d geometry arity allowed boundary
      (R.phi (surgerySwap R d geometry arity allowed boundary (R.alpha x.val))) = _
    rw [alpha_fixed]
    change surgerySwap R d geometry arity allowed boundary
      (R.rho (R.alpha (R.alpha x.val))) = _
    rw [R.alpha_involutive,swap_rho_fixed R d geometry arity allowed boundary _ outside]

private theorem local_returns (p : Position n)
    (retained : keep (n := n) R d (chart R d p)) (inner : p.1 ≠ 2) :
    ReturnArc (joined R d geometry arity allowed boundary) (keep (n := n) R d)
      (chart R d p) (rotationPerm R d geometry arity allowed boundary
        ⟨chart R d p,retained⟩).val (returnLength p) := by
  have good := (returnFacts allowed).2.2.2 p
    ((keep_chart_iff R d geometry arity allowed boundary p).mp retained) inner
  obtain ⟨positive,bounded,face_inner,endpoint,internal,erased⟩ := good
  have powers (j : ℕ) (hj : j ≤ returnLength p) :
      (joined R d geometry arity allowed boundary ^ j) (chart R d p) =
        chart R d ((localStep^[j]) p) :=
    joined_pow_chart R d geometry arity allowed boundary p j (fun i hi =>
      internal ⟨i,by omega⟩ (show i < returnLength p from by omega))
  refine ⟨positive,?_,?_⟩
  · rw [powers _ (by omega),endpoint]
    change _ = surgerySwap R d geometry arity allowed boundary
      (R.phi (surgerySwap R d geometry arity allowed boundary (R.alpha (chart R d p))))
    rw [alpha_chart,surgerySwap_chart,
      face_chart R d geometry arity allowed _ face_inner,surgerySwap_chart]
  · intro j hj hn
    rw [powers j (by omega)]
    intro kept
    exact (keep_chart_iff R d geometry arity allowed boundary _).mp kept
      (erased ⟨j,by omega⟩ hj hn)

theorem rotation_firstReturn : rotationPerm R d geometry arity allowed boundary =
    nextHitPerm (joined R d geometry arity allowed boundary) (keep (n := n) R d) := by
  apply Equiv.ext
  intro x
  by_cases internal : ∃ p : Position n, p.1 ≠ 2 ∧ chart R d p = x.val
  · obtain ⟨p,inner,value⟩ := internal
    rcases x with ⟨x,hx⟩
    dsimp at value
    subst x
    exact (nextHit_eq_of_returnArc _ _ ⟨chart R d p,hx⟩
      (rotationPerm R d geometry arity allowed boundary ⟨chart R d p,hx⟩)
      (local_returns R d geometry arity allowed boundary p hx inner)).symm
  · have outside : ∀ p : Position n, p.1 ≠ 2 → x.val ≠ chart R d p := by
      intro p inner same
      exact internal ⟨p,inner,same.symm⟩
    have steps := external_step R d geometry arity allowed boundary x outside
    apply (nextHit_eq_of_returnArc _ _ x
      (rotationPerm R d geometry arity allowed boundary x) (n := 1) ?_).symm
    refine ⟨by omega,?_,?_⟩
    · simpa only [pow_one,steps.1,steps.2]
    · intro j hj hn
      omega

end
end FourColor.FanHoleStar
