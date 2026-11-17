import MettapediaFourColor.EulerianFourStarNative
import MettapediaFourColor.PermutationCycleJoin

/-!
# Vertex cycles of the four-valent fold

Before deleting darts, two transpositions join the hub cycle to the two
opposite vertex cycles. The native face surgery computes exactly first
return on the surviving darts. This identifies the actual rotation, rather
than merely its vertex labels.
-/

namespace FourColor.EulerianFourStar

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open EulerianSphere EulerianDartGeometry PermutationFirstReturnRestriction
open GoertzelV24OrderedCutFaceReturnProfile

noncomputable section

def joinFlip : Perm Position := swap (0,0) (1,0) * swap (0,2) (1,2)

def rotatePosition (p : Position) : Position :=
  if p.1 = 0 then (0,p.2+1) else if p.1 = 1 then (2,p.2) else (1,p.2-1)

theorem joinFlip_no_rim : ∀ p : Position, p.1 ≠ 2 → (joinFlip p).1 ≠ 2 := by
  decide +kernel

theorem only_back_survives : ∀ p : Position, faceSwap p ∉ erasedPositions → p.1 = 3 := by
  decide +kernel

attribute [local instance] Classical.propDecidable

private def Returns {A : Type*} (p : Perm A) (hit : A → Prop) (x y : A) : Prop :=
  ∃ n, ReturnArc p hit x y n

private theorem Returns.one {A : Type*} (p : Perm A) (hit : A → Prop) (x : A) :
    Returns p hit x (p x) := ⟨1,by omega,by simp,by intro i hi hn; omega⟩

private theorem Returns.prepend {A : Type*} (p : Perm A) (hit : A → Prop) (x y : A)
    (skip : ¬ hit (p x)) (tail : Returns p hit (p x) y) : Returns p hit x y := by
  obtain ⟨n,positive,last,middle⟩ := tail
  refine ⟨n+1,by omega,?_,?_⟩
  · simpa only [pow_succ,Perm.mul_apply] using last
  · intro i hi hn
    by_cases first : i = 1
    · simpa only [first,pow_one] using skip
    · have pred : 0 < i-1 := by omega
      have eq : i = (i-1)+1 := by omega
      rw [eq,pow_succ,Perm.mul_apply]
      exact middle (i-1) pred (by omega)

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4) (minimum : ∀ v, 3 ≤ degree R v)

def joined : Perm R.D :=
  R.rho * joinFlip.viaEmbedding (chartEmbedding R d geometry four minimum)

include geometry four minimum

omit minimum in
theorem rho_chart (p : Position) (inner : p.1 ≠ 2) :
    R.rho (chart R d p) = chart R d (rotatePosition p) := by
  obtain ⟨a,i⟩ := p
  fin_cases a
  · exact rotate R d geometry four i
  · rfl
  · exact False.elim (inner rfl)
  · exact rotate_back R d geometry four i

theorem joined_chart (p : Position) (inner : p.1 ≠ 2) :
    joined R d geometry four minimum (chart R d p) =
      chart R d (rotatePosition (joinFlip p)) := by
  change R.rho (joinFlip.viaEmbedding (chartEmbedding R d geometry four minimum)
    (chart R d p)) = _
  rw [show joinFlip.viaEmbedding (chartEmbedding R d geometry four minimum) (chart R d p) =
      chart R d (joinFlip p) from Perm.viaEmbedding_apply _ _ p]
  exact rho_chart R d geometry four _ (joinFlip_no_rim p inner)

theorem joined_rim (i : Fin 4) :
    joined R d geometry four minimum (rim R d i) = R.rho (rim R d i) := by
  change R.rho (joinFlip.viaEmbedding (chartEmbedding R d geometry four minimum)
    (chart R d (2,i))) = _
  rw [show joinFlip.viaEmbedding (chartEmbedding R d geometry four minimum) (chart R d (2,i)) =
      chart R d (joinFlip (2,i)) from Perm.viaEmbedding_apply _ _ (2,i)]
  have fixed : joinFlip (2,i) = (2,i) := by fin_cases i <;> decide +kernel
  rw [fixed]
  rfl

theorem joined_back (i : Fin 4) :
    joined R d geometry four minimum (back R d i) = reverse R d (i-1) := by
  exact joined_chart R d geometry four minimum (3,i) (by change (3 : Fin 4) ≠ 2; decide)

theorem joined_spoke_even (i : Fin 4) (even : i = 0 ∨ i = 2) :
    joined R d geometry four minimum (spoke R d i) = rim R d i := by
  rcases even with rfl | rfl
  · exact joined_chart R d geometry four minimum (0,0) (by decide)
  · exact joined_chart R d geometry four minimum (0,2) (by decide)

theorem joined_reverse_even (i : Fin 4) (even : i = 0 ∨ i = 2) :
    joined R d geometry four minimum (reverse R d i) = spoke R d (i+1) := by
  rcases even with rfl | rfl
  · exact joined_chart R d geometry four minimum (1,0) (by decide)
  · exact joined_chart R d geometry four minimum (1,2) (by decide)

theorem joined_spoke_odd (i : Fin 4) (odd : i = 1 ∨ i = 3) :
    joined R d geometry four minimum (spoke R d i) = spoke R d (i+1) := by
  rcases odd with rfl | rfl
  · exact joined_chart R d geometry four minimum (0,1) (by decide)
  · exact joined_chart R d geometry four minimum (0,3) (by decide)

theorem joined_reverse_odd (i : Fin 4) (odd : i = 1 ∨ i = 3) :
    joined R d geometry four minimum (reverse R d i) = rim R d i := by
  rcases odd with rfl | rfl
  · exact joined_chart R d geometry four minimum (1,1) (by decide)
  · exact joined_chart R d geometry four minimum (1,3) (by decide)

theorem chart_missing (p : Position) (missing : p ∈ erasedPositions) :
    ¬ keep R d (chart R d p) := by
  intro kept
  exact (keep_chart_iff R d geometry four minimum p).mp kept missing

private theorem back_returns (i : Fin 4) :
    Returns (joined R d geometry four minimum) (keep R d) (back R d i)
      (surgerySwap R d geometry four minimum (back R d i)) := by
  change Returns _ _ (chart R d (3,i)) (surgerySwap R d geometry four minimum (chart R d (3,i)))
  rw [surgerySwap_chart]
  fin_cases i
  · have h := Returns.one (joined R d geometry four minimum) (keep R d) (back R d 0)
    rw [joined_back] at h
    exact h
  · apply Returns.prepend
    · rw [joined_chart R d geometry four minimum _ (by decide)]
      exact chart_missing R d geometry four minimum (1,0) (by decide +kernel)
    · rw [joined_chart R d geometry four minimum _ (by decide)]
      have h := Returns.one (joined R d geometry four minimum) (keep R d) (reverse R d 0)
      rw [joined_reverse_even R d geometry four minimum 0 (Or.inl rfl)] at h
      exact h
  · have h := Returns.one (joined R d geometry four minimum) (keep R d) (back R d 2)
    rw [joined_back] at h
    exact h
  · apply Returns.prepend
    · rw [joined_chart R d geometry four minimum _ (by decide)]
      exact chart_missing R d geometry four minimum (1,2) (by decide +kernel)
    · rw [joined_chart R d geometry four minimum _ (by decide)]
      have h := Returns.one (joined R d geometry four minimum) (keep R d) (reverse R d 2)
      rw [joined_reverse_even R d geometry four minimum 2 (Or.inr rfl)] at h
      exact h

private theorem returns_after_rotate (x : R.D)
    (step : joined R d geometry four minimum x = R.rho x)
    (retained : keep R d (surgerySwap R d geometry four minimum (R.rho x))) :
    Returns (joined R d geometry four minimum) (keep R d) x
      (surgerySwap R d geometry four minimum (R.rho x)) := by
  by_cases hit : R.rho x ∈ Set.range (chart R d)
  · obtain ⟨⟨a,i⟩,value⟩ := hit
    have allowed : faceSwap (a,i) ∉ erasedPositions := by
      apply (keep_chart_iff R d geometry four minimum _).mp
      rw [← surgerySwap_chart,value]
      exact retained
    have back := only_back_survives (a,i) allowed
    change a = 3 at back
    subst a
    apply Returns.prepend
    · rw [step,← value]
      exact chart_missing R d geometry four minimum (3,i) (by simp [erasedPositions])
    · rw [step,← value]
      exact back_returns R d geometry four minimum i
  · have fixed : surgerySwap R d geometry four minimum (R.rho x) = R.rho x :=
      Perm.viaEmbedding_apply_of_notMem _ _ _ hit
    rw [fixed,← step]
    exact Returns.one _ _ _

private theorem even_spoke_returns (i : Fin 4) (even : i = 0 ∨ i = 2)
    (retained : keep R d (surgerySwap R d geometry four minimum (R.rho (rim R d i)))) :
    Returns (joined R d geometry four minimum) (keep R d) (spoke R d i)
      (surgerySwap R d geometry four minimum (R.rho (rim R d i))) := by
  apply Returns.prepend
  · rw [joined_spoke_even R d geometry four minimum i even]
    exact chart_missing R d geometry four minimum (2,i) (by simp [erasedPositions])
  · rw [joined_spoke_even R d geometry four minimum i even]
    exact returns_after_rotate R d geometry four minimum _
      (joined_rim R d geometry four minimum i) retained

theorem rotation_value (x : FoldDart R d) :
    (rotationPerm R d geometry four minimum x).val = surgerySwap R d geometry four minimum
      (R.phi (surgerySwap R d geometry four minimum (R.alpha x.val))) := rfl

omit geometry four minimum in
theorem face_back (i : Fin 4) : R.phi (back R d i) = R.rho (rim R d i) := by
  change R.rho (R.alpha (R.alpha (rim R d i))) = _
  rw [R.alpha_involutive]

private theorem local_returns (p : Position) (retained : keep R d (chart R d p)) :
    Returns (joined R d geometry four minimum) (keep R d) (chart R d p)
      (rotationPerm R d geometry four minimum ⟨chart R d p,retained⟩).val := by
  have target := (rotationPerm R d geometry four minimum ⟨chart R d p,retained⟩).property
  rw [rotation_value,alpha_chart,surgerySwap_chart] at target ⊢
  have allowed := (keep_chart_iff R d geometry four minimum p).mp retained
  obtain ⟨a,i⟩ := p
  fin_cases a <;> fin_cases i
  all_goals try exact False.elim (allowed (by decide +kernel))
  · change Returns _ _ (spoke R d 1) (surgerySwap R d geometry four minimum (R.phi (back R d 2)))
    change keep R d (surgerySwap R d geometry four minimum (R.phi (back R d 2))) at target
    rw [face_back] at target ⊢
    apply Returns.prepend
    · rw [joined_spoke_odd R d geometry four minimum 1 (Or.inl rfl)]
      exact chart_missing R d geometry four minimum (0,2) (by decide +kernel)
    · rw [joined_spoke_odd R d geometry four minimum 1 (Or.inl rfl)]
      exact even_spoke_returns R d geometry four minimum 2 (Or.inr rfl) target
  · change Returns _ _ (spoke R d 3) (surgerySwap R d geometry four minimum (R.phi (back R d 0)))
    change keep R d (surgerySwap R d geometry four minimum (R.phi (back R d 0))) at target
    rw [face_back] at target ⊢
    apply Returns.prepend
    · rw [joined_spoke_odd R d geometry four minimum 3 (Or.inr rfl)]
      exact chart_missing R d geometry four minimum (0,0) (by decide +kernel)
    · rw [joined_spoke_odd R d geometry four minimum 3 (Or.inr rfl)]
      exact even_spoke_returns R d geometry four minimum 0 (Or.inl rfl) target
  · change Returns _ _ (reverse R d 1) (surgerySwap R d geometry four minimum (R.phi (back R d 1)))
    change keep R d (surgerySwap R d geometry four minimum (R.phi (back R d 1))) at target
    rw [face_back] at target ⊢
    apply Returns.prepend
    · rw [joined_reverse_odd R d geometry four minimum 1 (Or.inl rfl)]
      exact chart_missing R d geometry four minimum (2,1) (by decide +kernel)
    · rw [joined_reverse_odd R d geometry four minimum 1 (Or.inl rfl)]
      exact returns_after_rotate R d geometry four minimum _
        (joined_rim R d geometry four minimum 1) target
  · change Returns _ _ (reverse R d 3) (surgerySwap R d geometry four minimum (R.phi (back R d 3)))
    change keep R d (surgerySwap R d geometry four minimum (R.phi (back R d 3))) at target
    rw [face_back] at target ⊢
    apply Returns.prepend
    · rw [joined_reverse_odd R d geometry four minimum 3 (Or.inr rfl)]
      exact chart_missing R d geometry four minimum (2,3) (by decide +kernel)
    · rw [joined_reverse_odd R d geometry four minimum 3 (Or.inr rfl)]
      exact returns_after_rotate R d geometry four minimum _
        (joined_rim R d geometry four minimum 3) target

private theorem rotation_returns (x : FoldDart R d) :
    Returns (joined R d geometry four minimum) (keep R d) x.val
      (rotationPerm R d geometry four minimum x).val := by
  by_cases hit : x.val ∈ Set.range (chart R d)
  · obtain ⟨p,value⟩ := hit
    rcases x with ⟨x,hx⟩
    dsimp at value
    subst x
    exact local_returns R d geometry four minimum p hx
  · have outside : R.alpha x.val ∉ Set.range (chart R d) := by
      rintro ⟨p,value⟩
      apply hit
      refine ⟨reversePosition p,?_⟩
      rw [← alpha_chart,value,R.alpha_involutive]
    have fixed : surgerySwap R d geometry four minimum (R.alpha x.val) = R.alpha x.val :=
      Perm.viaEmbedding_apply_of_notMem _ _ _ outside
    have output : (rotationPerm R d geometry four minimum x).val =
        surgerySwap R d geometry four minimum (R.rho x.val) := by
      rw [rotation_value,fixed]
      change surgerySwap R d geometry four minimum (R.rho (R.alpha (R.alpha x.val))) = _
      rw [R.alpha_involutive]
    have step : joined R d geometry four minimum x.val = R.rho x.val := by
      change R.rho (joinFlip.viaEmbedding (chartEmbedding R d geometry four minimum) x.val) = _
      rw [show joinFlip.viaEmbedding (chartEmbedding R d geometry four minimum) x.val = x.val from
        Perm.viaEmbedding_apply_of_notMem _ _ _ hit]
    rw [output]
    exact returns_after_rotate R d geometry four minimum x.val step
      (output ▸ (rotationPerm R d geometry four minimum x).property)

/-- Exact cyclic order of the native fold: two joins, then first return.
This statement retains actual dart identities and all exterior rotations. -/
theorem rotation_firstReturn : rotationPerm R d geometry four minimum =
    nextHitPerm (joined R d geometry four minimum) (keep R d) := by
  apply Equiv.ext
  intro x
  obtain ⟨n,arc⟩ := rotation_returns R d geometry four minimum x
  exact (nextHit_eq_of_returnArc _ _ x (rotationPerm R d geometry four minimum x) arc).symm

end
end FourColor.EulerianFourStar
