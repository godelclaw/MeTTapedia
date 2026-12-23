import Mettapedia.Combinatorics.WitnessRigidity.NormalSpaceCore

/-!
# Reduction to the affine span of the outputs
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.NormalSpace
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I}

def post {Z : Type*} [AddCommGroup Z] [Module F Z] (g : Y →ₗ[F] Z)
    (B : Word I →ₗ[F] Word I →ₗ[F] Y) : Word I →ₗ[F] Word I →ₗ[F] Z where
  toFun x := g.comp (B x)
  map_add' x y := by ext; simp
  map_smul' t x := by ext; simp

omit [DecidableEq I] in
theorem map_value {Z : Type*} [AddCommGroup Z] [Module F Z] (g : Y →ₗ[F] Z)
    (x : Word I) : eval 0 (g.comp L) (post g B) x = g (eval 0 L B x) := by
  simp [eval,post]

omit [DecidableEq I] in
theorem linear_mem (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (x : Word I) : L x ∈ values L B := by
  have t := derivative_le L B 0 (LinearMap.mem_range_self (jacobian L B 0) x)
  simpa only [jacobian,map_zero,add_zero] using t

variable [Fintype I]

theorem reduce (p : Test d L B) [Module.Finite F (values L B)]
    (t : finrank F (values L B) = Fintype.card I) :
    L = 0 ∧ LinearIndependent F (Chord.square B) ∧
      ∃ c, Normal (eval d L B) d (Chord.square B) c := by
  let V := values L B
  let f : V ≃ₗ[F] (I → F) := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_pi];exact t)
  obtain ⟨g,e⟩ := f.toLinearMap.exists_extend
  have inj {x y : Y} (u : x ∈ V) (v : y ∈ V) (a : g x = g y) : x = y := by
    have z : f ⟨x,u⟩ = f ⟨y,v⟩ := by
      change f.toLinearMap _ = f.toLinearMap _
      rw [← e]
      exact a
    exact congrArg Subtype.val (f.injective z)
  have s : ∀ x, legal x → ∀ y, ¬legal y →
      eval 0 (g.comp L) (post g B) x ≠ eval 0 (g.comp L) (post g B) y := by
    intro x h y k r
    rw [map_value,map_value] at r
    have w := inj (value_mem L B x) (value_mem L B y) r
    exact p.sep x h y k (by simpa only [eval,zero_add,add_assoc] using congrArg (d + ·) w)
  obtain ⟨_,z,b,_,c,n⟩ := structure_of le_rfl s
  refine ⟨?_,LinearIndependent.of_comp g b,c,?_⟩
  · apply LinearMap.ext
    intro x
    exact inj (linear_mem L B x) (V.zero_mem) (by rw [LinearMap.zero_apply,map_zero]; exact LinearMap.congr_fun z x)
  intro x
  have q : ∀ i, Chord.square B i ∈ V :=
    fun i => (core_le p (centre_signs (fun _ => 0))).trans (derivative_le _ _ _) (square_mem B i)
  have w : eval 0 L B x = ∑ i, score c x i • Chord.square B i := by
    apply inj (value_mem _ _ _) (V.sum_mem fun i _ => V.smul_mem _ (q i))
    rw [← map_value g,n,map_sum,zero_add]
    exact sum_congr rfl fun i _ => (map_smul g _ _).symm
  rw [← w]
  simp only [eval,zero_add,add_assoc]

end Mettapedia.Combinatorics.WitnessRigidity.NormalSpace
