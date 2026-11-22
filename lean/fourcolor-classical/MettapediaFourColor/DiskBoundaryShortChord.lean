import MettapediaFourColor.DiskBoundaryInteriorInterval
import MettapediaFourColor.IndexedDiskReflection
import MettapediaFourColor.NativeSimpleCore

/-!
# Short chord arcs in the actual twelve-port disk

A chord at two ports of degree at most four occupies matching star
positions at its two ends. A two-edge arc would force a degree-two
port. A four-edge arc peels two triangular corners. Its last triangle
must either be empty, giving a degree-two port, or contain a degree-three
interior vertex if at most one intermediate port exceeds degree four.
-/
namespace FourColor.DiskBoundaryShortChord

open Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24HexFaceRungType TriangularDiskDouble IndexedTriangularDisk EulerianSphere
open DiskBoundaryChordExclusion
open DiskBoundaryChordInterval (interior_position_at)
open DiskBoundaryInteriorInterval (interior_gap_at mixed_impossible_at)

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (C : Cap R (step 9))
  (simple : NativeSimpleCore.Simple R) (lower : ∀ i, 3 ≤ degree R (C.port i))

local notation "src" => R.vertOf
local notation "dst[" d "]" => R.vertOf (R.alpha d)

include lower in
theorem aligned (a b : Fin 12) (q : R.D) (source : src q = C.port a)
    (target : dst[q] = C.port b) (ends : b ≠ a - 1 ∧ b ≠ a + 1)
    (first : degree R (C.port a) ≤ 4) (last : degree R (C.port b) ≤ 4) :
    (R.rho (edge R C a) = q ∧ R.rho (edge R C b) = R.alpha q) ∨
    (R.rho q = finish R C a ∧ R.rho (R.alpha q) = finish R C b) := by
  have backward : dst[R.alpha q] = C.port a := by
    simpa only [R.alpha_involutive] using source
  have qEdge : q ≠ edge R C a := by
    intro same
    rw [same,edge_target] at target
    exact ends.1 (C.port.injective target.symm)
  have qFinish : q ≠ finish R C a := by
    intro same
    rw [same,finish_target] at target
    exact ends.2 (C.port.injective target.symm)
  have backEdge : R.alpha q ≠ edge R C b := by
    intro same
    rw [same,edge_target] at backward
    exact ends.2 (by rw [← C.port.injective backward,sub_add_cancel])
  have backFinish : R.alpha q ≠ finish R C b := by
    intro same
    rw [same,finish_target] at backward
    exact ends.1 (by rw [← C.port.injective backward,add_sub_cancel_right])
  rcases interior_position_at R C a first q source qEdge qFinish with aFirst | aLast <;>
    rcases interior_position_at R C b last (R.alpha q) target backEdge backFinish
      with bFirst | bLast
  · exact Or.inl ⟨aFirst,bFirst⟩
  · exact (mixed_impossible_at R C a b q (lower _) aFirst bLast).elim
  · exact (mixed_impossible_at R C b a (R.alpha q) (lower _) bFirst
      (by simpa only [R.alpha_involutive] using aLast)).elim
  · exact Or.inr ⟨aLast,bLast⟩

include lower in
theorem endpoint_four (a b : Fin 12) (q : R.D) (source : src q = C.port a)
    (target : dst[q] = C.port b) (ends : b ≠ a - 1 ∧ b ≠ a + 1)
    (first : degree R (C.port a) ≤ 4) (last : degree R (C.port b) ≤ 4) :
    degree R (C.port a) = 4 := by
  by_contra lacks
  have three : degree R (C.port a) = 3 := by have := lower a; omega
  have turn (d : R.D) (atA : src d = C.port a) : R.rho (R.rho (R.rho d)) = d := by
    have star := DiskBoundaryChordInterval.star R C (C.port a)
    have period := star.pow_card_apply (a := d) (by simp [RotationSystem.dartsAt,atA])
    change (R.rho ^ degree R (C.port a)) d = d at period
    rw [three] at period
    simpa only [pow_succ,pow_zero,Perm.one_apply,Perm.mul_apply] using period
  rcases aligned R C lower a b q source target ends first last with toFirst | toLast
  · have closes := turn (edge R C a) (edge_source R C a)
    rw [toFirst.1] at closes
    have wrong : R.rho q = finish R C a :=
      R.rho.injective (closes.trans (forward R C a).symm)
    exact mixed_impossible_at R C b a (R.alpha q) (lower _) toFirst.2
      (by simpa only [R.alpha_involutive] using wrong)
  · have wrong := turn q source
    rw [toLast.1,forward] at wrong
    exact mixed_impossible_at R C a b q (lower _) wrong toLast.2

private theorem first_target (b : Fin 12) (q : R.D)
    (first : R.rho (edge R C b) = R.alpha q) : dst[R.rho q] = C.port (b - 1) := by
  have face := congrArg src (first_back R C b (R.alpha q) first)
  change src (R.phi (R.phi (R.alpha q))) = dst[edge R C b] at face
  rw [R.vert_phi_eq_vert_alpha,RotationSystem.phi_apply,R.alpha_involutive,edge_target] at face
  exact face

include simple lower in
private theorem last_two (a : Fin 12) (q : R.D) (position : R.rho q = finish R C a)
    (target : dst[q] = C.port ((a + 1) + 1)) : False := by
  have edgeTarget := (last_child_target R C a q position).trans target
  apply interior_gap_at R C (a + 1) (lower _)
  apply simple
  · rw [R.vert_rho,edge_source,finish_source]
  · rw [edgeTarget,finish_target]

include simple lower in
private theorem first_two (a : Fin 12) (q : R.D) (bFirst : R.rho (edge R C (a + 2)) = R.alpha q)
    (source : src q = C.port a) : False := by
  have equal : (a + 2) - 1 = a + 1 := (by decide +kernel : ∀ i : Fin 12, (i + 2) - 1 = i + 1) a
  have finish : R.rho q = finish R C a := simple _ _
    (by rw [R.vert_rho,source,finish_source])
    (by rw [first_target R C (a + 2) q bFirst,equal,finish_target])
  exact mixed_impossible_at R C (a + 2) a (R.alpha q) (lower _) bFirst
    (by simpa only [R.alpha_involutive] using finish)

include C in
private theorem triangle (d : R.D) (inner : dartOrbitFace R d ≠ outer R) :
    R.phi (R.phi (R.phi d)) = d := by
  have count := C.geometry.triangles _ inner
  rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit] at count
  have period := (faceOrbit_isCycleOn R d).pow_card_apply (R.mem_faceOrbit_self d)
  rw [count] at period
  simpa only [pow_succ,pow_zero,Perm.one_apply,Perm.mul_apply] using period

include C in
private theorem inner (i : Fin 12) (d : R.D) (source : src d = C.port i)
    (target : dst[d] ≠ C.port (i - 1)) : dartOrbitFace R d ≠ outer R := by
  intro onFace
  have equal : (⟨d,onFace⟩ : OuterDart R) = ⟨edge R C i,edge_outer R C i⟩ :=
    C.geometry.outer_simple (source.trans (edge_source R C i).symm)
  exact target ((congrArg (fun d => dst[d]) (congrArg Subtype.val equal)).trans (edge_target R C i))

include C in
private theorem card_le_of_return (d : R.D) (k : ℕ) (positive : 0 < k)
    (closes : (R.rho ^ k) d = d) : degree R (src d) ≤ k := by
  have star := DiskBoundaryChordInterval.star R C (src d)
  exact Nat.le_of_dvd positive ((star.pow_apply_eq (by simp [RotationSystem.dartsAt])).mp closes)

include C in
private theorem degree_five_turn (d : R.D) (five : degree R (src d) = 5) :
    R.rho (R.rho (R.rho (R.rho (R.rho d)))) = d := by
  have star := DiskBoundaryChordInterval.star R C (src d)
  have period := star.pow_card_apply (a := d) (by simp [RotationSystem.dartsAt])
  change (R.rho ^ degree R (src d)) d = d at period
  rw [five] at period
  simpa only [pow_succ,pow_zero,Perm.one_apply,Perm.mul_apply] using period

include C in
private theorem all_three_targets (d : R.D) (small : degree R (src d) ≤ 3)
    (e : R.D) (same : src e = src d) :
    dst[e] = dst[d] ∨ dst[e] = dst[R.rho d] ∨ dst[e] = dst[R.rho (R.rho d)] := by
  have star := DiskBoundaryChordInterval.star R C (src d)
  obtain ⟨n,bound,value⟩ := star.exists_pow_eq (a := d) (b := e)
    (by simp [RotationSystem.dartsAt]) (by simp [RotationSystem.dartsAt,same])
  change n < degree R (src d) at bound
  have cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · exact Or.inl (congrArg (fun d => dst[d]) (by
      simpa only [pow_zero,Perm.one_apply] using value.symm))
  · exact Or.inr (Or.inl (congrArg (fun d => dst[d]) (by
      simpa only [pow_one] using value.symm)))
  · exact Or.inr (Or.inr (congrArg (fun d => dst[d]) (by
      simpa only [pow_succ,pow_zero,Perm.one_apply,Perm.mul_apply] using value.symm)))

include simple lower in
private theorem first_four (a : Fin 12) (q : R.D) (source : src q = C.port a)
    (target : dst[q] = C.port (a + 4)) (aFirst : R.rho (edge R C a) = q)
    (bFirst : R.rho (edge R C (a + 4)) = R.alpha q) (aLow : degree R (C.port a) ≤ 4)
    (upper : ∀ i, degree R (C.port i) ≤ 5)
    (oneLow : degree R (C.port (a + 1)) ≤ 4 ∨ degree R (C.port (a + 3)) ≤ 4)
    (interior : ∀ v, (∀ i, C.port i ≠ v) → 5 ≤ degree R v) : False := by
  let x := a + 1
  let y := a + 2
  let z := a + 3
  have bBefore : (a + 4) - 1 = z := (by decide +kernel : ∀ i : Fin 12, (i + 4) - 1 = i + 3) a
  have xNext : x + 1 = y := (by decide +kernel : ∀ i : Fin 12, (i + 1) + 1 = i + 2) a
  have yNext : y + 1 = z := (by decide +kernel : ∀ i : Fin 12, (i + 2) + 1 = i + 3) a
  have zPrev : z - 1 = y := by rw [← yNext,add_sub_cancel_right]
  let f := R.rho q
  have fSource : src f = C.port a := (R.vert_rho _).trans source
  have fTarget : dst[f] = C.port z := by rw [first_target R C (a + 4) q bFirst,bBefore]
  have fNotEdge : f ≠ edge R C a := by
    intro same
    have read : dst[f] = C.port (a - 1) :=
      (congrArg (fun d => dst[d]) same).trans (edge_target R C a)
    rw [fTarget] at read
    have index := C.port.injective read
    exact (by decide +kernel : ∀ i : Fin 12, i + 3 ≠ i - 1) a index
  have fNotFinish : f ≠ finish R C a := by
    intro same
    have equality := (congrArg (fun d => dst[d]) same).trans (finish_target R C a)
    rw [fTarget] at equality
    exact (by decide +kernel : ∀ i : Fin 12, i + 3 ≠ i + 1) a (C.port.injective equality)
  have fTurn : R.rho f = finish R C a := by
    rcases interior_position_at R C a aLow f fSource fNotEdge fNotFinish with first | last
    · rw [aFirst] at first
      have equal := congrArg (fun d => dst[d]) first
      rw [target,fTarget] at equal
      exact ((by decide +kernel : ∀ i : Fin 12, i + 4 ≠ i + 3) a (C.port.injective equal)).elim
    · exact last
  let t := R.rho (edge R C x)
  have tSource : src t = C.port x := (R.vert_rho _).trans (edge_source R C x)
  have tTarget : dst[t] = C.port z := (last_child_target R C a f fTurn).trans fTarget
  have faceA : R.rho (R.alpha t) = R.alpha f := by
    have close := cube_reverse R C x
    change R.phi (R.phi (R.phi (finish R C a))) = finish R C a at close
    have next : R.phi (finish R C a) = t := by
      change R.phi (R.alpha (edge R C x)) = R.rho (edge R C x)
      simp only [RotationSystem.phi_apply,R.alpha_involutive]
    have fromF : R.phi (R.alpha f) = finish R C a := by
      simpa only [RotationSystem.phi_apply,R.alpha_involutive] using fTurn
    rw [next,← fromF] at close
    exact R.phi.injective close
  have faceB : R.rho (R.alpha f) = finish R C z := by
    have close := first_back R C (a + 4) (R.alpha q) bFirst
    change R.phi (R.phi (R.alpha q)) = R.alpha (edge R C (a + 4)) at close
    have fromQ : R.phi (R.alpha q) = f := by
      simp only [f,RotationSystem.phi_apply,R.alpha_involutive]
    rw [fromQ] at close
    change R.phi f = R.alpha (edge R C (z + 1))
    rw [(by decide +kernel : ∀ i : Fin 12, (i + 3) + 1 = i + 4) a]
    exact close
  have tNotLast : R.rho t ≠ finish R C x := by
    intro last
    exact last_two R C simple lower x t last (by rw [xNext,yNext]; exact tTarget)
  have tzNotFirst : R.rho (edge R C z) ≠ R.alpha t := by
    intro first
    apply tNotLast
    apply simple
    · rw [R.vert_rho,tSource,finish_source]
    · rw [first_target R C z t first,zPrev,finish_target,xNext]
  have zHigh : 4 < degree R (C.port z) := by
    by_contra! ordinary
    have fromZ : dst[R.alpha t] = C.port x := by simpa only [R.alpha_involutive] using tSource
    have notEdge : R.alpha t ≠ edge R C z := by
      intro same
      rw [same,edge_target,zPrev] at fromZ
      exact (by decide +kernel : ∀ i : Fin 12, i + 2 ≠ i + 1) a (C.port.injective fromZ)
    have notFinish : R.alpha t ≠ finish R C z := by
      intro same
      rw [same,finish_target] at fromZ
      exact (by decide +kernel : ∀ i : Fin 12, (i + 3) + 1 ≠ i + 1) a (C.port.injective fromZ)
    rcases interior_position_at R C z ordinary (R.alpha t) tTarget notEdge notFinish
      with first | last
    · exact tzNotFirst first
    · rw [faceA] at last
      have equal := congrArg (fun d => dst[d]) last
      change dst[R.alpha f] = dst[finish R C z] at equal
      rw [R.alpha_involutive,fSource,finish_target] at equal
      exact (by decide +kernel : ∀ i : Fin 12, i ≠ (i + 3) + 1) a (C.port.injective equal)
  have zFive : degree R (C.port z) = 5 := by have := upper z; omega
  have xLow : degree R (C.port x) ≤ 4 := oneLow.resolve_right (not_le_of_gt zHigh)
  let p := R.rho t
  have pSource : src p = C.port x := (R.vert_rho _).trans tSource
  have pNotEdge : p ≠ edge R C x := by
    intro same
    have equal : t = finish R C x := R.rho.injective (same.trans (forward R C x).symm)
    have read := congrArg (fun d => dst[d]) equal
    rw [tTarget,finish_target,xNext] at read
    exact (by decide +kernel : ∀ i : Fin 12, i + 3 ≠ i + 2) a (C.port.injective read)
  have pTurn : R.rho p = finish R C x := by
    rcases interior_position_at R C x xLow p pSource pNotEdge tNotLast with first | last
    · have same : R.rho (R.rho (edge R C x)) = R.rho (edge R C x) := first.symm
      exact (DiskBoundaryInteriorInterval.short_return_at R C x (lower _) 1 (by decide) (by decide)
        (R.rho.injective same)).elim
    · exact last
  let w := dst[p]
  let u := R.alpha (R.phi p)
  have fromT : R.phi (R.alpha t) = p := by
    simp only [RotationSystem.phi_apply,R.alpha_involutive,p]
  have tInside := inner R C z (R.alpha t) tTarget (by
    rw [R.alpha_involutive,tSource,zPrev]
    exact fun equal => (by decide +kernel : ∀ i : Fin 12, i + 1 ≠ i + 2) a (C.port.injective equal))
  have uTurn : R.rho u = R.alpha t := by
    have close := triangle R C (R.alpha t) tInside
    rw [fromT] at close
    exact close
  have uSource : src u = C.port z := by
    rw [← R.vert_rho u,uTurn]
    exact tTarget
  have uTarget : dst[u] = w := by
    simp only [u,R.alpha_involutive,R.vert_phi_eq_vert_alpha,w]
  have zTurn : R.rho (edge R C z) = u := by
    have close := degree_five_turn R C u (by rw [uSource,zFive])
    rwa [uTurn,faceA,faceB,forward] at close
  let s := R.rho (edge R C y)
  have sSource : src s = C.port y := (R.vert_rho _).trans (edge_source R C y)
  have sTarget : dst[s] = w := by
    have same := last_child_target R C x p pTurn
    rwa [xNext] at same
  have toX : R.rho (R.alpha s) = R.alpha p := by
    have close := cube_reverse R C y
    rw [← xNext] at close
    change R.phi (R.phi (R.phi (finish R C x))) = finish R C x at close
    have fromP : R.phi (R.alpha p) = finish R C x := by
      simpa only [RotationSystem.phi_apply,R.alpha_involutive] using pTurn
    have intoS : R.phi (finish R C x) = s := by
      simp only [finish,xNext,RotationSystem.phi_apply,R.alpha_involutive,s]
    rw [intoS,← fromP] at close
    exact R.phi.injective close
  have toY : R.rho (R.alpha u) = R.alpha s := by
    have close := cube_reverse R C z
    rw [← yNext] at close
    change R.phi (R.phi (R.phi (finish R C y))) = finish R C y at close
    have next : R.phi (finish R C y) = u := by
      simp only [finish,yNext,RotationSystem.phi_apply,R.alpha_involutive,zTurn]
    rw [next] at close
    have link : src (R.phi u) = w := (R.vert_phi_eq_vert_alpha _).trans uTarget
    have read : dst[R.phi u] = C.port y := by
      rw [← R.vert_phi_eq_vert_alpha,close,finish_source]
    change R.phi u = R.alpha s
    exact simple _ _ (link.trans sTarget.symm)
      (by rw [R.alpha_involutive,sSource]; exact read)
  have toZ : R.rho (R.alpha p) = R.alpha u := R.alpha_involutive _ |>.symm
  have small : degree R w ≤ 3 := card_le_of_return R C (R.alpha p) 3 (by decide) (by
    change R.rho (R.rho (R.rho (R.alpha p))) = R.alpha p
    rw [toZ,toY,toX])
  have targets (e : R.D) (atW : src e = w) :
      dst[e] = C.port x ∨ dst[e] = C.port z ∨ dst[e] = C.port y := by
    have read := all_three_targets R C (R.alpha p) small e atW
    simpa only [toZ,toY,R.alpha_involutive,pSource,uSource,sSource] using read
  have away (i : Fin 12) : C.port i ≠ w := by
    intro same
    have aTarget := targets (edge R C i) ((edge_source R C i).trans same)
    have bTarget := targets (finish R C i) ((finish_source R C i).trans same)
    rw [edge_target] at aTarget
    rw [finish_target] at bTarget
    have choose : ∀ a i : Fin 12, (i - 1 = a + 1 ∨ i - 1 = a + 3 ∨ i - 1 = a + 2) →
        (i + 1 = a + 1 ∨ i + 1 = a + 3 ∨ i + 1 = a + 2) → i = a + 2 := by decide +kernel
    have read (j : Fin 12) (h : C.port j = C.port x ∨ C.port j = C.port z ∨
        C.port j = C.port y) : j = x ∨ j = z ∨ j = y := by
      rcases h with h | h | h
      · exact Or.inl (C.port.injective h)
      · exact Or.inr (Or.inl (C.port.injective h))
      · exact Or.inr (Or.inr (C.port.injective h))
    have atY : i = y := choose a i (read _ aTarget) (read _ bTarget)
    exact R.no_self_loops s
      (sSource.trans ((congrArg C.port atY).symm.trans (same.trans sTarget.symm)))
  have bound := interior w away
  omega

include simple lower in
theorem avoid_two (a : Fin 12) (q : R.D) (source : src q = C.port a)
    (target : dst[q] = C.port (a + 2)) (aLow : degree R (C.port a) ≤ 4)
    (bLow : degree R (C.port (a + 2)) ≤ 4) : False := by
  have spread : a + 2 ≠ a - 1 ∧ a + 2 ≠ a + 1 :=
    (by decide +kernel : ∀ i : Fin 12, i + 2 ≠ i - 1 ∧ i + 2 ≠ i + 1) a
  rcases aligned R C lower a (a + 2) q source target spread aLow bLow with first | last
  · exact first_two R C simple lower a q first.2 source
  · exact last_two R C simple lower a q last.1 (by
      rw [(by decide +kernel : ∀ i : Fin 12, (i + 1) + 1 = i + 2) a]; exact target)

include simple lower in
theorem avoid_four (a : Fin 12) (q : R.D) (source : src q = C.port a)
    (target : dst[q] = C.port (a + 4)) (aLow : degree R (C.port a) ≤ 4)
    (bLow : degree R (C.port (a + 4)) ≤ 4)
    (upper : ∀ i, degree R (C.port i) ≤ 5)
    (oneLow : degree R (C.port (a + 1)) ≤ 4 ∨ degree R (C.port (a + 3)) ≤ 4)
    (interior : ∀ v, (∀ i, C.port i ≠ v) → 5 ≤ degree R v) : False := by
  have spread : a + 4 ≠ a - 1 ∧ a + 4 ≠ a + 1 :=
    (by decide +kernel : ∀ i : Fin 12, i + 4 ≠ i - 1 ∧ i + 4 ≠ i + 1) a
  rcases aligned R C lower a (a + 4) q source target spread aLow bLow with first | last
  · exact first_four R C simple lower a q source target first.1 first.2 aLow upper oneLow interior
  let M := IndexedDiskReflection.reflect R
  let D := IndexedDiskReflection.cap R C
  let b := -(a + 4)
  have atA : -(b + 4) = a := (by decide +kernel : ∀ i : Fin 12, -(-(i + 4) + 4) = i) a
  have mSource : M.vertOf (R.alpha q) = D.port b := by
    change dst[q] = C.port (-b)
    simpa only [b,neg_neg] using target
  have mTarget : M.vertOf (M.alpha (R.alpha q)) = D.port (b + 4) := by
    change dst[R.alpha q] = C.port (-(b + 4))
    rw [R.alpha_involutive,atA]
    exact source
  have mFirst : M.rho (edge M D b) = M.alpha q := by
    change R.rho.symm (edge (IndexedDiskReflection.reflect R) D b) = R.alpha q
    rw [IndexedDiskReflection.edge_eq R C b]
    apply R.rho.injective
    rw [Equiv.apply_symm_apply,last.2]
    dsimp [b]
    rw [neg_neg]
  have mLast : M.rho (edge M D (b + 4)) = M.alpha (R.alpha q) := by
    change R.rho.symm (edge (IndexedDiskReflection.reflect R) D (b + 4)) = R.alpha (R.alpha q)
    rw [IndexedDiskReflection.edge_eq R C (b + 4),atA,R.alpha_involutive]
    apply R.rho.injective
    rw [Equiv.apply_symm_apply,last.1]
  apply first_four M D simple (fun i => lower (-i)) b (R.alpha q) mSource mTarget mFirst mLast
  · change degree R (C.port (-b)) ≤ 4
    simpa only [b,neg_neg] using bLow
  · exact fun i => upper (-i)
  · change degree R (C.port (-(b + 1))) ≤ 4 ∨ degree R (C.port (-(b + 3))) ≤ 4
    have next : -(b + 1) = a + 3 := (by decide +kernel : ∀ i : Fin 12, -(-(i+4)+1)=i+3) a
    have prev : -(b + 3) = a + 1 := (by decide +kernel : ∀ i : Fin 12, -(-(i+4)+3)=i+1) a
    rw [next,prev]
    exact oneLow.symm
  · intro v away
    apply interior v
    intro i equal
    exact away (-i) (by change C.port (-(-i)) = v; rwa [neg_neg])

end
end FourColor.DiskBoundaryShortChord
