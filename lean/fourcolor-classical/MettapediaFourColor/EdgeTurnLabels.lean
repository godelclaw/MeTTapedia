import Mathlib.Data.Fintype.CardEmbedding
import MettapediaFourColor.EdgeTurnRoot

/-!
# Exactly twenty-four complete witnesses for each valid marking
-/
namespace FourColor.EdgeTurn
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24StellarDualStructure EulerianSphere
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (geo : Geometry R)

open GoertzelV24FaceDualConnectedness

variable {b : R.D → F2} {C T : (rotationPrimalGraph R).Coloring Color}
open Equiv

def Frame := {p : Color × Color × Color // p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2}

instance : Fintype Frame := by unfold Frame; infer_instance

def three : Frame ≃ (Fin 3 ↪ Color) where
  toFun p := ⟨![p.val.1,p.val.2.1,p.val.2.2],by
    rcases p with ⟨⟨a,b,c⟩,ab,ac,bc⟩
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> grind⟩
  invFun f := ⟨(f 0,f 1,f 2),f.injective.ne (by decide),f.injective.ne (by decide),
    f.injective.ne (by decide)⟩
  left_inv _ := rfl
  right_inv f := by ext i; fin_cases i <;> rfl

theorem twenty_four : Fintype.card Frame = 24 := by
  rw [Fintype.card_congr three,Fintype.card_embedding_eq,
    show Fintype.card Color = 4 by decide,Fintype.card_fin]
  rfl

theorem relabel (a b c d e f : Color) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (de : d ≠ e) (df : d ≠ f) (ef : e ≠ f) :
    ∃ r : Perm Color, r a = d ∧ r b = e ∧ r c = f := by
  let s := swap a d
  let t := s.trans (swap (s b) e)
  have sd : s a = d := swap_apply_left a d
  have td : t a = d := by
    change swap (s b) e (s a) = d
    rwa [swap_apply_of_ne_of_ne (s.injective.ne ab) (sd ▸ de : s a ≠ e)]
  have te : t b = e := swap_apply_left _ _
  refine ⟨t.trans (swap (t c) f),?_,?_,swap_apply_left _ _⟩
  · exact (swap_apply_of_ne_of_ne (t.injective.ne ac) (by rwa [td])).trans td
  exact (swap_apply_of_ne_of_ne (t.injective.ne bc) (by rwa [te])).trans te

include geo

def start (geo : Geometry R) (d : R.D)
    (C : (rotationPrimalGraph R).Coloring Color) : Frame :=
  ⟨(C (R.vertOf d),C (R.vertOf (R.alpha d)),C (tip R d)),proper3 R geo C d⟩

theorem bijective {b : R.D → F2} (d : R.D)
    (h : ∃ C : (rotationPrimalGraph R).Coloring Color, Displays R C b) :
    Function.Bijective (fun C : {C : (rotationPrimalGraph R).Coloring Color // Displays R C b} =>
      start R geo d C.val) := by
  constructor
  · intro P Q e
    have eq := congrArg Subtype.val e
    have v := Prod.mk.inj eq
    exact Subtype.ext (determines R geo (d := d) P.property Q.property
      ⟨v.1,Prod.mk.inj v.2⟩)
  obtain ⟨P,hP⟩ := h
  rintro ⟨⟨a,b,c⟩,ab,ac,bc⟩
  obtain ⟨u,v,w⟩ := proper3 R geo P d
  obtain ⟨s,x,y,z⟩ := relabel _ _ _ a b c u v w ab ac bc
  exact ⟨⟨(rotationPrimalGraph R).recolorOfEmbedding s.toEmbedding P,
    fun d => (hP d).trans s.injective.eq_iff.symm⟩,
    Subtype.ext (Prod.ext x (Prod.ext y z))⟩

theorem witnesses (simple : Function.Injective R.endpoints) {b : R.D → F2}
    (h : Local R b) :
    Nat.card {C : (rotationPrimalGraph R).Coloring Color // Displays R C b} = 24 := by
  rw [Nat.card_congr (Equiv.ofBijective _ (bijective R geo R.outer (paint R geo simple h))),
    Nat.card_eq_fintype_card,twenty_four]

end
end FourColor.EdgeTurn
