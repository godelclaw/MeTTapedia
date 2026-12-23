import Mettapedia.Combinatorics.WitnessRigidity.DetachLocal
import Mettapedia.Combinatorics.WitnessRigidity.CrossVanish

/-!
# Isolating a letter with no centre where both columns are nonzero

The first component of z is the letter sum. The second component
is its original first entry. The contribution at one site is normalized
to vanish at the zero letter.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Detach
open scoped Classical Pointwise
open Module Cross Cross.Ternary SumFactor
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y} {i j : I}

def slot (i : I) (z : Letter) : Word I := Pi.single i (z.2,z.1-z.2)

def piece (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y) (i : I) :=
  poly (L (horizontal i)) (L (upright i)) (B (horizontal i) (horizontal i))
    (crossTerm B (horizontal i) (upright i)) (B (upright i) (upright i))

theorem slot_eq (i : I) (z : Letter) :
    slot i z = z.1 • horizontal i + z.2 • upright i := by
  funext k
  by_cases e : k = i
  · simp [slot,horizontal,upright,e,sub_eq_add_neg]
  simp [slot,horizontal,upright,e]

theorem slot_valid {p : Word I} (a : legal p) (e : p i = 0) (z : Letter) :
    legal (p + slot i z) ↔ valid z := by
  have t : (z.2,z.1-z.2) ≠ ((1,2) : Letter) ∧ (z.2,z.1-z.2) ≠ (2,1) ↔ valid z :=
    (by decide : ∀ z : Letter, (z.2,z.1-z.2) ≠ ((1,2) : Letter) ∧
      (z.2,z.1-z.2) ≠ (2,1) ↔ (z.1 = 0 → z.2 = 0)) z
  constructor
  · intro h
    exact t.mp (by simpa [e,slot] using h i)
  intro h k
  by_cases u : k = i
  · simpa [slot,u,e] using t.mpr h
  simpa [slot,u] using a k

theorem on_slot (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (i : I) (z : Letter) : eval 0 L B (slot i z) = piece L B i z := by
  simp only [slot_eq,eval,piece,poly,crossTerm,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,smul_add,smul_smul,sq,mul_comm z.2 z.1]
  abel

variable [Fintype I]

theorem outside (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y)
    (q : quietAt L B i) {p : Word I} (e : p i = 0) (b : Bool) :
    crossTerm B p (axis i b) = 0 := by
  have u : p = ∑ j, slot j ((p j).1 + (p j).2,(p j).1) := by
    funext j
    simp [slot,Finset.sum_apply,Pi.single_apply]
  rw [u]
  simp only [crossTerm,map_sum,LinearMap.sum_apply,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  by_cases n : j = i
  · simp [n,e,slot_eq]
  have h : crossTerm B (horizontal j) (axis i b) = 0 := axes_of sep q n true b
  have v : crossTerm B (upright j) (axis i b) = 0 := axes_of sep q n false b
  simp only [slot_eq,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
  rw [add_add_add_comm,← smul_add,← smul_add]
  simp only [crossTerm] at h v
  rw [h,v,smul_zero,smul_zero,add_zero]

theorem split (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y)
    (q : quietAt L B i) {p : Word I} (e : p i = 0) (z : Letter) :
    eval d L B (p + slot i z) = piece L B i z + eval d L B p := by
  have h : crossTerm B p (horizontal i) = 0 := outside sep q e true
  have v : crossTerm B p (upright i) = 0 := outside sep q e false
  have o : crossTerm B p (slot i z) = 0 := by
    simp only [slot_eq,crossTerm,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
    rw [add_add_add_comm,← smul_add,← smul_add]
    simp only [crossTerm] at h v
    rw [h,v,smul_zero,smul_zero,add_zero]
  rw [Ternary.expand,← on_slot]
  simp only [jacobian,LinearMap.add_apply,LinearMap.flip_apply,eval,crossTerm] at o ⊢
  linear_combination (norm := abel) o

end Mettapedia.Combinatorics.WitnessRigidity.Detach
