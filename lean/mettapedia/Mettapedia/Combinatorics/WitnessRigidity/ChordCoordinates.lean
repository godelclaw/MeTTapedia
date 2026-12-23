import Mettapedia.Combinatorics.WitnessRigidity.ChordRows

/-!
# The projected radial map is affine when vertical terms disappear
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Chord
open scoped Classical
open Finset Module Cross Cross.Ternary Turn
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ : Form Y} {i j : I} {c : Word I}

def base (t : I → F) : Word I := fun i => (0,t i)

def up (I : Type*) : (I → F) →ₗ[F] Word I where
  toFun y i := (y i,-y i)
  map_add' x y := by ext i <;> simp [add_comm]
  map_smul' t x := by ext i <;> simp

def word (t y : I → F) := base t + up I y

omit [DecidableEq I] in
theorem sign_word {t : I → F} (s : bright t) (y : I → F) : signs (word t y) := by
  intro i
  simpa [word,base,up,add_left_comm,add_assoc] using s i

theorem up_unit (i : I) : up I (unit i) = upright i := by
  ext j <;> by_cases n : j = i <;> simp [up,unit,upright,n]

theorem word_shift (t y : I → F) (i : I) :
    word t (y + unit i) = rise (word t y) i 1 := by
  simp [word,rise,up_unit,add_assoc]

theorem ray_base (t : I → F) (i : I) : ray (base t) i = t i • horizontal i := by
  ext j <;> by_cases n : j = i <;> simp [base,ray,horizontal,n]

theorem ray_word (t y : I → F) (i : I) :
    ray (word t y) i = ray (base t) i + y i • upright i := by
  ext j <;> by_cases n : j = i <;> simp [word,base,up,ray,upright,n]

structure Blind (μ : Form Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y) : Prop where
  vertical : ∀ i j, μ (crossTerm B (upright i) (upright j)) = 0
  own : ∀ i, μ (crossTerm B (horizontal i) (upright i)) = 0

def row (μ : Form Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y) (i : I) : Row I :=
  μ.comp ((B (horizontal i) + B.flip (horizontal i)).comp (up I))

theorem row_apply (μ : Form Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y) (i : I) (y : I → F) :
    row μ B i y = μ (crossTerm B (horizontal i) (up I y)) := rfl

def height (μ : Form Y) (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (t : I → F) (i : I) := μ (D L B (base t) i)

def start (μ : Form Y) (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (t : I → F) (i : I) := μ (A L B (base t) i)

theorem Blind.own_slope (h : Blind μ B) (t d : I → F) (i : I) :
    slope (row μ B) t d i (unit i) = d i := by
  change t i * row μ B i (unit i) + d i * unit i i = _
  rw [row_apply,up_unit,h.own]
  simp [unit]

variable [Fintype I]

theorem Blind.zero (h : Blind μ B) (y : I → F) (i : I) :
    μ (crossTerm B (up I y) (upright i)) = 0 := by
  have e : up I y = ∑ j, y j • upright j := by
    funext j
    simp [up,upright,Finset.sum_apply,Pi.single_apply]
  rw [e]
  simp only [crossTerm,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    ← sum_add_distrib,← smul_add]
  apply sum_eq_zero
  intro j _
  change y j • μ (crossTerm B (upright j) (upright i)) = 0
  rw [h.vertical,smul_zero]

theorem Blind.height_eq (h : Blind μ B) (L : Word I →ₗ[F] Y) (t y : I → F) (i : I) :
    μ (D L B (word t y) i) = height μ L B t i := by
  change μ (jacobian L B (base t + up I y) (upright i)) = _
  rw [jac_add,map_add,h.zero,add_zero]
  rfl

theorem Blind.affine (h : Blind μ B) (L : Word I →ₗ[F] Y) (t y : I → F) (i : I) :
    μ (A L B (word t y) i) =
      start μ L B t i + slope (row μ B) t (height μ L B t) i y := by
  have e : μ (crossTerm B (up I y) (ray (base t) i)) = t i * row μ B i y := by
    rw [ray_base,row_apply]
    simp [crossTerm,mul_add,add_comm]
  change μ (jacobian L B (word t y) (ray (word t y) i)) = _
  rw [ray_word,map_add,map_smul,map_add,map_smul]
  change μ (jacobian L B (base t + up I y) _) + y i * μ (D L B (word t y) i) = _
  rw [h.height_eq,jac_add,map_add,e]
  change start μ L B t i + _ + _ =
    start μ L B t i + (t i * row μ B i y + height μ L B t i * y i)
  rw [add_assoc,mul_comm (y i)]

end Mettapedia.Combinatorics.WitnessRigidity.Chord
