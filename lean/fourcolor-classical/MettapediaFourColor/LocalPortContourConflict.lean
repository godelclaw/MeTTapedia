import MettapediaFourColor.LocalPortContourOffset

/-!
# One incident conflict or two opposed requests witness every failure
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
namespace Contour
open Moment.Chamber.Layer
variable {W : Type} {H : SimpleGraph W} {s : W → F2} {x y u v : W}
  {ask : W → W → F2 → Prop} {a b : F2}

open RimWord Moment.Chamber.Layer.Batch

def Conflict (H : SimpleGraph W) (s : W → F2) (ask : W → W → F2 → Prop) :=
  (∃ x y, Same H s x y ∧ ask x y 1) ∨
    ∃ x y i j, Same H s x i ∧ Same H s y j ∧ ask x y 0 ∧ ask i j 1

theorem agrees_iff : Agrees H s ask ↔ ¬ Conflict H s ask := by
  constructor
  · rintro c (⟨_,_,p,r⟩|⟨_,_,_,_,p,q,r,t⟩)
    · exact one_ne_zero (c.internal p r)
    exact zero_ne_one (c.parallel p q r t)
  intro h
  constructor
  · intro i j k p r
    by_contra ne
    have e := (show ∀ x : F2, x ≠ 0 → x = 1 by decide +kernel) k ne
    exact h (.inl ⟨i,j,p,e ▸ r⟩)
  intro i j l m a b p q r t
  by_contra n
  rcases (show ∀ a b : F2, a ≠ b → a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0
    by decide +kernel) _ _ n with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h (.inr ⟨i,j,l,m,p,q,r,t⟩)
  exact h (.inr ⟨l,m,i,j,p.symm,q.symm,t,r⟩)

def Blocked (H : SimpleGraph W) (p : W → Ink) (d e : Ink) (ask : W → W → F2 → Prop) :=
  Conflict H (readBit d p) (Offset (readBit e p) ask)

variable {d e : Ink} {p : W → Ink}
  (disk : Integrates H) (ok : Vertex.Proper H p)
  (d0 : d ≠ 0) (e0 : e ≠ 0) (ne : d ≠ e)
  (rev : ∀ ⦃x y a⦄, ask x y a → ask y x a) (edge : ∀ ⦃x y a⦄, ask x y a → H.Adj x y)
include disk ok d0 e0 ne rev edge

theorem separates_iff :
    (∃ c, Batch.Separates H p d c ∧ Meets ask c) ↔ ¬ Blocked H p d e ask := by
  have back : ∀ ⦃x y a⦄, Offset (readBit e p) ask x y a → Offset (readBit e p) ask y x a := by
    intro x y a r
    unfold Offset
    rw [add_comm (readBit e p y)]
    exact rev r
  have near : ∀ ⦃x y a⦄, Offset (readBit e p) ask x y a → H.Adj x y :=
    fun _ _ _ r => edge r
  rw [read_supply d0 e0 ne ok,supply_iff back disk near,agrees_iff]
  rfl

theorem round_iff :
    (∃ q, Round H p q d ∧ Meets ask (readBit e q)) ↔ ¬ Blocked H p d e ask := by
  rw [← separates_iff disk ok d0 e0 ne rev edge]
  constructor
  · rintro ⟨q,h,b⟩
    exact ⟨_,h.separates e0 ne,b⟩
  rintro ⟨c,sep,f⟩
  obtain ⟨q,l,same⟩ := Batch.realize ok d0 e0 ne sep
  exact ⟨q,l,show Meets ask (readBit e q) from (funext same : readBit e q = c).symm ▸ f⟩

end Contour
end
end FourColor.Augment.Local.Port.Dual
