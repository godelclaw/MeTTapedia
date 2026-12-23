import Mettapedia.Combinatorics.WitnessRigidity.ChordShear

/-!
# A centre with zero vertical derivatives rules out mixed vertical terms
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Chord
open scoped Classical
open Finset Module Cross Cross.Ternary Turn
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ : Form Y} {i j : I} {c : Word I}

def tilted (t : I → F) (i : I) := horizontal i + t i • upright i
def centre (t : I → F) : Word I := fun i => (t i, 1 - t i)

omit [DecidableEq I] in
theorem centre_signs (t : I → F) : signs (centre t) := by
  intro i
  simp [centre]

theorem centre_ray (t : I → F) (i : I) : ray (centre t) i = tilted t i := by
  ext j <;> by_cases n : j = i <;> simp [centre,tilted,ray,horizontal,upright,n,sub_eq_add_neg]

omit [DecidableEq I] in
theorem polar (B : Word I →ₗ[F] Word I →ₗ[F] Y) (x y : Word I) :
    jacobian 0 B x y = crossTerm B x y := by
  simp [jacobian,crossTerm]

variable [Fintype I]

structure Split (B : Word I →ₗ[F] Word I →ₗ[F] Y) (t : I → F) : Prop where
  vanish : ∀ i j, crossTerm B (tilted t i) (upright j) = 0

variable {t : I → F}

theorem Split.base_zero (h : Split B t) (k : I) : D 0 B (centre t) k = 0 := by
  have e : centre t = ∑ j, tilted t j := by
    funext j
    simp [← centre_ray,ray,Finset.sum_apply,Pi.single_apply]
  change jacobian 0 B (centre t) (upright k) = 0
  rw [polar]
  conv_lhs => rw [e]
  simp only [crossTerm,map_sum,LinearMap.sum_apply,← sum_add_distrib]
  exact sum_eq_zero fun j _ => h.vanish j k

theorem Split.free (h : Split B t) (p : Test d 0 B) :
    LinearIndependent F (A 0 B (centre t)) := by
  obtain ⟨u,ind⟩ := transversal (sound d 0 B p.sep _ (centre_signs t))
  let J := (jacobian 0 B (centre t)).rangeRestrict
  have e (i : I) : select u (radial J (centre t)) (vertical J) i = radial J (centre t) i := by
    cases t' : u i
    · exfalso
      apply ind.ne_zero i
      simp only [select,t']
      exact Subtype.ext (h.base_zero i)
    simp only [select,t',↓reduceIte]
  have z : LinearIndependent F (radial J (centre t)) := funext e ▸ ind
  exact z.map' _ (Submodule.ker_subtype _)

theorem Split.collide (h : Split B t) (p : Test d 0 B) (n : j ≠ i)
    (q : along (crossTerm B (upright i) (upright j))
      (crossTerm B (upright i) (upright i))) : False := by
  obtain ⟨a,nz,e⟩ := q
  let x := tilted t j + upright j
  have g : legal x := by
    intro k
    by_cases b : k = j
    · subst k
      simp only [x,tilted,horizontal,upright,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same]
      exact (by decide : ∀ v : F,
        let z : F × F := (0,1) + v • ((1,-1) : F × F) + (1,-1)
        z ≠ (1,2) ∧ z ≠ (2,1)) _
    simp [x,tilted,horizontal,upright,b]
    decide
  have bad : ¬legal (x + a • upright i) := by
    intro r
    have u := r i
    have z : x i = 0 := by simp [x,tilted,horizontal,upright,n.symm]
    rw [Pi.add_apply,z,zero_add,Pi.smul_apply,upright,Pi.single_eq_same] at u
    exact (by decide : ∀ a : F, a ≠ 0 → ¬(a • ((1,-1) : F × F) ≠ (1,2) ∧
        a • ((1,-1) : F × F) ≠ (2,1))) _ nz u
  have r : jacobian 0 B x (upright i) = a • (-square B i) := by
    rw [show x = tilted t j + upright j from rfl,jac_add,polar,h.vanish,zero_add]
    rw [diagonal_value] at e
    simpa [crossTerm,add_comm] using e
  apply p.sep _ g _ bad
  rw [Ternary.expand d 0 B x (a • upright i),map_smul,r,
    map_smul,map_smul,LinearMap.smul_apply,smul_neg,smul_neg]
  simp [square]

theorem Split.diagonal (h : Split B t) (p : Test d 0 B) : Turn.diagonal B := by
  intro i j n
  by_contra v
  let c := centre t
  let w := rise c i 1
  have eq (k : I) : D 0 B w k = crossTerm B (upright i) (upright k) := by
    rw [show w = rise (centre t) i 1 from rfl,rise_D,h.base_zero,zero_add,one_smul]
  have a (k : I) (m : k ≠ i) : A 0 B w k = A 0 B c k := by
    rw [show w = rise c i 1 from rfl,rise_A,ite_eq_right m,add_zero,R,centre_ray,
      h.vanish,smul_zero,add_zero]
  have u := p.pattern (rise_signs (centre_signs t) i 1)
  have f := h.free p
  obtain ⟨k,l⟩ := u.match_of_both j (by rw [eq];exact v) (by rw [a j n];exact f.ne_zero j)
  have b : k = i := by
    by_contra m
    have g : A 0 B w k = A 0 B w j := (u.same l).symm
    rw [a k m,a j n] at g
    exact l.diff (f.injective g)
  subst k
  have q : along (D 0 B w j) (D 0 B w i) := l.rel.symm
  rw [eq,eq] at q
  exact h.collide p n q

end Mettapedia.Combinatorics.WitnessRigidity.Chord
