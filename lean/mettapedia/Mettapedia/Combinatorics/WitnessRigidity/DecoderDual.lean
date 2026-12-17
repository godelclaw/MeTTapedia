import Mettapedia.Combinatorics.WitnessRigidity.DecoderNorm

/-!
# An obstruction from the dual of the observation space

A polynomial vanishing at every unused word, multiplied by parity,
gives an affine dependency of the decoded observations. Its squared
norm is unchanged. For at most four holes, one can always arrange
nonzero norm if there are at least as many coordinates as holes.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Observation

open Spin

variable {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
  {c : X → Finset J} {d k r : ℕ} {V : Set (X → F)}

def IsotropicDual (V : Set (X → F)) : Prop :=
  ∀ μ, (∀ f ∈ power V 1, pair μ f = 0) → pair μ μ = 0

/-- All polynomials of degree below k-d in the ideal of the unused
words must have zero squared norm on the whole k-cube. -/
theorem Decodes.norm (h : Decodes V c d) (iso : IsotropicDual V)
    {g : Finset J → F} (cost : Cost g r) (lt : r+d < Fintype.card J)
    (miss : ∀ z, z ∉ Set.range c → g z = 0) : pair g g = 0 := by
  let μ (x) := twist g (c x)
  have change (p : Finset J → F) : pair μ (fun x => p (c x)) = pair (twist g) p := by
    exact Fintype.sum_of_injective c h.inj _ _ (by intro z hz; simp [twist,miss z hz])
      (fun _ => rfl)
  have z : pair μ μ = 0 := by
    apply iso
    intro f hf
    have a := h.power_le 1 hf
    rw [one_mul] at a
    obtain ⟨p,hp,e⟩ := power_bits.mp a
    rw [funext e,change]
    have w := (cost.mul hp).degree univ (by simpa using lt)
    rw [powerset_univ] at w
    simpa only [pair,twist,mul_assoc] using w
  have t := (change (twist g)).symm.trans z
  refine Eq.trans ?_ t
  apply sum_congr rfl
  intro x _
  rw [twist,mul_mul_mul_comm,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]

def axis : Option J → Finset J → F
  | none => fun _ => 1
  | some i => spin i

omit [Fintype J] in
theorem axis_linear (i : Option J) : LinearForm (axis i) := by
  cases i
  · exact LinearForm.const _
  · exact spin_linear _

theorem axis_orth (i j : Option J) (ne : i ≠ j) : pair (axis i) (axis j) = 0 := by
  let f (z) := axis i z * axis j z
  have rev : ∃ t, ∀ z, f (Spin.turn t z) = -f z := by
    cases i with
    | none =>
      cases j with
      | none => contradiction
      | some r => exact ⟨r,by simp [f,axis]⟩
    | some r =>
      refine ⟨r,?_⟩
      cases j with
      | none => simp [f,axis]
      | some s => simp [f,axis,spin_other (show s ≠ r from fun e => ne (by rw [e]))]
  obtain ⟨t,rev⟩ := rev
  have e := Equiv.sum_comp (Function.Involutive.toPerm (Spin.turn t) (turn_turn t)) f
  change (∑ z, f (Spin.turn t z)) = ∑ z, f z at e
  simp_rw [rev,sum_neg_distrib] at e
  exact (show ∀ z : F, -z = z → z = 0 by decide) _ e

theorem affine_miss (H : Finset (Finset (Fin k))) (few : H.card ≤ min 4 k) :
    ∃ g : Finset (Fin k) → F, LinearForm g ∧ (∀ z ∈ H, g z = 0) ∧ pair g g ≠ 0 := by
  let e := Option.map (Fin.castLE (show H.card ≤ k by omega))
  let C (i : Option (Fin H.card)) := axis (e i)
  have inj : Function.Injective e := by
    rintro (_|i) (_|j) h <;> simp [e] at h ⊢
    exact Fin.ext (by simpa using congrArg Fin.val h)
  have nz (i) (z) : C i z ≠ 0 := by
    unfold C
    cases e i <;> simp [axis]
  obtain ⟨a,h,ne⟩ := sign_relation (X := H) (fun i z => C i z.val) (fun i z => nz i z.val)
    (by simp) (by simp;omega)
  have n (i) : pair (C i) (C i) = (2:F)^k := by
    simp [pair,sq (nz i _),Fintype.card_finset]
  refine ⟨fun z => ∑ i, a i * C i z,?_,fun z hz => h ⟨z,hz⟩,?_⟩
  · simp_rw [mul_comm (a _) (C _ _)]
    exact LinearForm.sum (fun i _ => (axis_linear _).mul_right _)
  rw [norm_sum C n (fun i j d => axis_orth _ _ (inj.ne d))]
  exact mul_ne_zero ne (pow_ne_zero _ (by decide))

theorem IsotropicDual.width (iso : IsotropicDual V) (big : d+1 < k)
    (few : 2^k ≤ Fintype.card X + min 4 k) : ¬CanDecode V d k := by
  rintro ⟨c,h⟩
  let H := (univ.image c)ᶜ
  have size : H.card ≤ min 4 k := by
    unfold H
    rw [card_compl,card_image_of_injective _ h.inj,card_univ,
      Fintype.card_finset,Fintype.card_fin]
    omega
  obtain ⟨g,b,z,n⟩ := affine_miss H size
  exact n (h.norm iso b.cost (by rw [Fintype.card_fin];omega) (fun x hx =>
    z x (mem_compl.mpr (by simpa using hx))))

end Mettapedia.Combinatorics.WitnessRigidity.Observation
