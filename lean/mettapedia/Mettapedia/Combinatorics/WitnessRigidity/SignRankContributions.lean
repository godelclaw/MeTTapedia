import Mettapedia.Combinatorics.WitnessRigidity.SignRankCode

/-!
# The contributions of quiet sites in a common output space
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.SignRank
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord Mettapedia.Combinatorics.WitnessRigidity.NormalSpace Twins Detach
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {S : Finset I} {s : I → F} {i j : I}

variable [Fintype I]

theorem quiet (p : Test d L B) (i : I) : quietAt L B i :=
  fun c s => p.quiet (diagonal p) c s i

theorem form (p : Test d L B) (i : I) :
    let S := flats B univ
    ∃ (s : F) (u v : Y), (i ∈ S → s ≠ 0) ∧ ∀ z,
      piece L B i (coords z) = blend u v (symbol (decide (i ∈ S)) s z) := by
  intro S
  let c : Word I := fun j => if j = i then 0 else (0,1)
  have a : background c i := ⟨by simp [c],fun j t => by simp [c,t]⟩
  have e (b : Bool) : jacobian L B c (axis i b) = L (axis i b) := by
    have h := Detach.outside p.sep (quiet p i) a.1 b
    simp only [jacobian,crossTerm,LinearMap.add_apply,LinearMap.flip_apply] at h ⊢
    linear_combination (norm := abel) h
  have u : jacobian L B c (horizontal i) = L (horizontal i) := e true
  have v : jacobian L B c (upright i) = L (upright i) := e false
  have h := local_test_of (quiet p i) a
  dsimp only at h
  rw [u,v] at h
  by_cases n : B (upright i) (upright i) = 0
  · have m : i ∈ S := Finset.mem_filter.mpr ⟨mem_univ _,n⟩
    rw [n] at h
    have w : L (upright i) ≠ 0 := v ▸ test_zero p.sep a.legal a.1 n
    obtain ⟨s,t,f⟩ := Detach.flat h w
    refine ⟨s,L (horizontal i),L (upright i),fun _ => t,fun z => ?_⟩
    simp only [piece,n,f,Function.comp_apply,symbol,m,decide_true,↓reduceIte]
  have m : i ∉ S := fun e => n (Finset.mem_filter.mp e).2
  obtain ⟨s,f⟩ := Detach.curved h n
  refine ⟨s,B (upright i) (upright i),0,fun a => (m a).elim,fun z => ?_⟩
  simp [piece,f,symbol,m,scale,blend]

theorem together (p : Test d L B) (x : Word I) :
    eval d L B x = d + ∑ i, piece L B i (coords (x i)) := by
  have g (S : Finset I) : eval d L B (∑ i ∈ S, slot i (coords (x i))) =
      d + ∑ i ∈ S, piece L B i (coords (x i)) := by
    induction S using Finset.induction_on with
    | empty => simp [eval]
    | @insert i S n ih =>
      have t : (∑ j ∈ S, slot j (coords (x j))) i = 0 := by
        rw [Finset.sum_apply]
        exact sum_eq_zero fun j h => by simp [slot,show i ≠ j from fun e => n (e ▸ h)]
      rw [sum_insert n,sum_insert n,add_comm (slot i _),Detach.split p.sep (quiet p i) t,ih]
      abel
  convert g univ using 2
  funext i
  simp [slot,coords,Finset.sum_apply,Pi.single_apply]

end Mettapedia.Combinatorics.WitnessRigidity.SignRank
