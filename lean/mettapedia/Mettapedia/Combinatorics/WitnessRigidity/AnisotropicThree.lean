import Mettapedia.Combinatorics.WitnessRigidity.AnisotropicActivity

/-!
# A matched block and a single radial column
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Anisotropic
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord NormalSpace Twins
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I} {e : F} {α β : Form Y}

variable [Fintype I] {k : I} (h : Chart d L B c i j e α β) (g : Witness L B c i j k μ)
include h g

theorem three (b : F) (w : I → F) (u : ∀ l, l ≠ i → l ≠ j → w l = 0)
    {t : F} (n : t ≠ 0) :
    let f := fun l => localPair μ (β + b • μ) L B c w l t
    f i + f j + f k = 0 := by
  intro f
  have v := Twins.total h.test h.signs μ (β + b • μ) w n
  have q : ∑ l ∈ insert k ({i,j} : Finset I), f l = 0 := by
    refine Eq.trans (sum_subset (subset_univ _) ?_) v
    intro l _ m
    simp only [mem_insert,mem_singleton,not_or] at m
    have d : μ (D L B c l) = 0 := g.kill (vmem L B c l)
    simp only [f,localPair,g.only l m.1,u l m.2.1 m.2.2,zero_mul,add_zero,
      LinearMap.add_apply,LinearMap.smul_apply,h.t l m.2.1 m.2.2,d,smul_zero]
    exact (by decide : ∀ x y t : F, readPair t 0 0 x y = 0) _ _ _
  rw [sum_insert (by simp [g.left,g.right]),sum_pair h.link.diff.symm,add_comm] at q
  exact q

theorem evaluate (y b : F) :
    let w := stepPair i j e 1 y
    even y (μ (A L B c k)) b ((β+b • μ) (NormalSpace.polar B w k))
      (μ (change L B c w i)) (μ (change L B c w j)) (μ (change L B c w k)) := by
  intro w t n
  let f := β + b • μ
  have ee : e*e = 1 := (by decide : ∀ e : F, e ≠ 0 → e*e = 1) _ h.ne
  have fz (l) : f (D L B c l) = β (D L B c l) := by
    simp [f,show μ (D L B c l) = 0 from g.kill (vmem L B c l)]
  have fi : f (D L B c i) = 1 := (fz _).trans h.w
  have fk : f (D L B c k) = 0 := (fz _).trans (h.t k g.left g.right)
  have bd : β (E B i i) = 0 := congrArg Prod.fst h.zero.2
  have be : e * β (E B i j) = 0 := congrArg (fun x : Triple => x.2.2) h.zero.2
  have fd : f (E B i i) = b := by simp [f,bd,g.square]
  have mu : e * μ (E B i j) = 1 := (h.equal μ g.kill).symm.trans g.square
  have fe : e * f (E B i j) = b := by
    simp only [f,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,mul_add,be,zero_add]
    rw [mul_left_comm,mu,mul_one]
  have wi : w i = 1 := by simp [w,stepPair,unit,h.link.diff.symm]
  have wj : w j = e*y := by simp [w,stepPair,unit,h.link.diff]
  have wk : ∀ l, l ≠ i → l ≠ j → w l = 0 := by intro l m n; simp [w,stepPair,unit,m,n]
  have row (l : Form Y) (a : F) (u : l (E B i i) = a) (v : e*l (E B i j) = a) :
      l (NormalSpace.polar B w i) = a*(1+y) ∧ e*l (NormalSpace.polar B w j) = a*(1+y) := by
    unfold w
    rw [step_polar,step_polar,NormalSpace.swap B j i,← h.eq,u]
    constructor
    · rw [mul_right_comm e y,v];ring
    rw [mul_add,one_mul,v,← mul_assoc,← mul_assoc,ee];ring
  obtain ⟨a₁,a₂⟩ := row μ 1 g.square mu
  obtain ⟨d₁,d₂⟩ := row f b fd fe
  have v := three h g b w wk n
  change localPair μ f L B c w i t + localPair μ f L B c w j t + localPair μ f L B c w k t = 0 at v
  unfold localPair at v
  rw [wi,wj,wk k g.left g.right,g.only _ g.left.symm,g.only _ g.right.symm,fi,fk,
    a₁,d₁,mul_right_comm e y,a₂,flipSign t _ (f (D L B c j)) _ _ e h.ne,
    d₂,h.orient,map_smul,smul_eq_mul,← mul_assoc e e,ee,fi] at v
  simpa only [one_mul,zero_mul,add_zero,zero_add,mul_comm (1+y) y] using v

end Mettapedia.Combinatorics.WitnessRigidity.Anisotropic
