import Mettapedia.Combinatorics.WitnessRigidity.ChordWeights

/-!
# Independent ternary marks and the exact size of the legal image
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Chord
open scoped Classical
open Finset Module Cross Cross.Ternary Turn
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] {d : Y}

def mark (r : F) (z : F × F) := (z.1 - r * total z)^2 - (total z)^2

def score (t : I → F) (x : Word I) : I → F := fun i => mark (t i) (x i)

theorem legal_mark (r : F) (z : F × F) :
    (z ≠ (1,2) ∧ z ≠ (2,1)) ↔ mark r z ≠ 1 := by revert r z; decide

theorem legal_score (t : I → F) (x : Word I) :
    legal x ↔ ∀ i, score t x i ≠ 1 := forall_congr' (fun i => legal_mark (t i) (x i))

def bit (a : Bool) : F := if a then -1 else 0

def encode (t : I → F) (b : I → Bool) : Word I :=
  fun i => if b i then (t i,1-t i) else (0,0)

theorem encode_score (t : I → F) (b : I → Bool) : score t (encode t b) = bit ∘ b := by
  funext i
  exact (by decide : ∀ t : F, ∀ b : Bool, mark t (if b then (t,1-t) else (0,0)) = bit b) _ _

theorem marks (t : I → F) :
    score t '' {x | legal x} = Set.range (fun b : I → Bool => bit ∘ b) := by
  ext y
  constructor
  · rintro ⟨x,g,rfl⟩
    have e := (legal_score t x).mp g
    refine ⟨fun i => decide (score t x i ≠ 0),funext fun i => ?_⟩
    exact (by decide : ∀ a : F, a ≠ 1 → bit (decide (a ≠ 0)) = a) _ (e i)
  rintro ⟨b,rfl⟩
  refine ⟨encode t b,(legal_score t _).mpr ?_,encode_score _ _⟩
  rw [encode_score]
  exact fun i => (by decide : ∀ b, bit b ≠ 1) (b i)

variable [Fintype I]

def Normal (P : Word I → Y) (d : Y) (w : I → Y) (t : I → F) :=
  ∀ x, P x = d + ∑ i, score t x i • w i

variable {P : Word I → Y} {t : I → F} {w : I → Y}

theorem Normal.fibres (h : Normal P d w t) (ind : LinearIndependent F w) (x y : Word I) :
    P x = P y ↔ score t x = score t y := by
  rw [h x,h y,add_right_inj]
  exact ⟨fun e => ind.fintypeLinearCombination_injective
    (by simpa only [Fintype.linearCombination_apply] using e),fun e => by rw [e]⟩

theorem Normal.separates (h : Normal P d w t) (ind : LinearIndependent F w) :
    ∀ x, legal x → ∀ y, ¬legal y → P x ≠ P y := by
  intro x g y n e
  apply n
  rw [legal_score t,← (h.fibres ind _ _).mp e]
  exact (legal_score t x).mp g

theorem Normal.exact (h : Normal P d w t) (ind : LinearIndependent F w) :
    (P '' {x | legal x}).ncard = 2 ^ Fintype.card I := by
  let f (z : I → F) := d + Fintype.linearCombination F w z
  have inj : Function.Injective (fun b : I → Bool => f (bit ∘ b)) := by
    intro b c e
    have g := ind.fintypeLinearCombination_injective (add_left_cancel e)
    exact funext fun i => (by decide : Function.Injective bit) (congrFun g i)
  have e : P = f ∘ score t := funext fun x => (h x).trans
    (by simp only [Function.comp_apply,f,Fintype.linearCombination_apply])
  rw [e,Set.image_comp,marks,← Set.range_comp]
  change (Set.range (fun b : I → Bool => f (bit ∘ b))).ncard = _
  simpa [Nat.card_eq_fintype_card,Fintype.card_fun] using Set.ncard_range_of_injective inj

variable [DecidableEq I] {B : Word I →ₗ[F] Word I →ₗ[F] Y}

theorem Split.local_mark (h : Split B t) (p : Test d 0 B) (x : Word I) (i : I) :
    B (ray x i) (ray x i) = score t x i • square B i := by
  let a := total (x i)
  let b := (x i).1 - t i * a
  let u := tilted t i
  let v := upright i
  have r : ray x i = a • u + b • v := decompose x i t
  have e : B u v + B v u = 0 := h.vanish i i
  have z : B u u = -square B i := h.negative p i
  rw [r]
  change B (a • u + b • v) (a • u + b • v) = (b^2-a^2) • square B i
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_add,
    sub_smul,sq,mul_smul,z,smul_neg]
  have g : a • b • B v u + b • a • B u v = 0 := by
    rw [smul_comm b a,← smul_add,← smul_add,add_comm (B v u),e,smul_zero,smul_zero]
  change - (a • a • square B i) + a • b • B v u +
    (b • a • B u v + b • b • square B i) = _
  linear_combination (norm := abel) g

theorem Split.normal (h : Split B t) (p : Test d 0 B) :
    Normal (eval d 0 B) d (square B) t := by
  intro x
  have e : x = ∑ j, ray x j := by
    funext j
    simp [ray,Finset.sum_apply,Pi.single_apply]
  have z : -B x x = ∑ i, A 0 B x i := by
    change -B x x = ∑ i, jacobian 0 B x (ray x i)
    rw [← map_sum,← e,polar,crossTerm,twice]
  simp_rw [h.localize p,h.local_mark p,sum_neg_distrib,neg_inj] at z
  rw [eval,LinearMap.zero_apply,add_zero,z]

end Mettapedia.Combinatorics.WitnessRigidity.Chord
