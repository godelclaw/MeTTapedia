import MettapediaFourColor.HexLayerQuery

/-!
# Which replies each two-pole request permits
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexLayer
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open SimpleGraphDartRotation Region RimWord RingCut HexEar
variable {W : Type} {H : SimpleGraph W} {A B : Set W} {z y : Fin 6 → W} {v u : W}
  {ρ : Data H}

abbrev Job := Fin 6 × ℕ × List ℕ
def jobs : List Job :=
  [(0,1234566,[121212,121213,121232,121312,121313,121323,123123,123132,123212,123213,123232]),
   (0,1234567,[
     121212,121213,121232,121313,121314,121343,123124,123134,123142,123143,123212,123214,123242]),
   (0,6264767,[121213,121234,123213,123214,123234,123243]),
   (0,6274567,[121312,121314,121324,121342,123412,123413,123423,123432]),
   (0,6274767,[121313,121323,121343,123414,123424,123434]),
   (0,61274767,[123212,123232,123242,123414,123424,123434]),
   (0,61674767,[121212,121232,121313,121323,121343]),
   (0,71274567,[123123,123124,123132,123134,123142,123143]),
   (0,71637567,[123212,123213,123214,123412,123413,123414]),
   (0,76237567,[121312,121313,121314,123412,123413,123414]),
   (0,76267567,[121212,121213,123212,123213,123214]),
   (1,6264767,[123132,123134,123232,123234,123432,123434]),
   (1,6267567,[121213,121313,121314,123134,123234,123434]),
   (1,6274567,[121232,121234,121342,121343,123142,123143,123242,123243]),
   (1,71274567,[121323,121324,123123,123124,123423,123424]),
   (1,71637567,[121312,121342,123132,123142,123412,123432]),
   (1,76237567,[121232,121342,123142,123212,123242,123412]),
   (1,76267567,[121212,121312,123132,123232,123432]),
   (2,1234567,[
     121212,121232,121312,121313,121314,121343,123143,123232,123242,123243,123413,123423,123432]),
   (2,6274567,[121213,121234,121314,121324,123124,123134,123214,123234]),
   (2,71274567,[123123,123143,123213,123243,123413,123423])]

def collapse (m : ℕ) (i : Node) := Fin.ofNat 8 (m / 10^(7-i.val) % 10)

abbrev correct (r : Job) :=
  let f := collapse r.2.1
  Direct f ∧ Safe f ∧ ∀ n ∈ names, n ∈ r.2.2 ∨
    ∀ a, First f (turn r.1 (HexEar.word n)) a → ∀ b, ¬ Last f (turn r.1 (HexEar.word n)) a b

set_option maxHeartbeats 4000000 in
-- Each request checks the fibres, retained edges and all colour choices on the poles.
theorem correct_jobs : ∀ j ∈ jobs, correct j := by decide +kernel

theorem Supplies.reply (s : Fence H A B z) (a : Supplies (erase H (· ∈ B)) z)
    (j : Job) (m : j ∈ jobs) :
    ∃ n ∈ j.2.2, RingCut.Visits (erase H (· ∈ B)) z (HexEar.word n) := by
  obtain ⟨d,u,all⟩ := correct_jobs j m
  obtain ⟨p,q,h,t,g⟩ := a j.1 _ d u
  have legal (i) : (p ∘ z) i ≠ (p ∘ z) (i + 1) :=
    h ⟨(s.outside _).2,(s.outside _).2,s.rim i⟩
  obtain ⟨n,k,σ,l⟩ := labelled legal
  have e : RingCut.Visits (erase H (· ∈ B)) z (HexEar.word n) := by
    rw [← l]
    exact RingCut.Visits.rename ⟨p,h,rfl⟩ σ
  have same : (σ ∘ q) ∘ ring = turn j.1 (HexEar.word n) := by
    rw [← l,Function.comp_assoc,← t]
    rfl
  have a : OnPieces pairCap (collapse j.2.1) (σ ∘ q) :=
    fun _ _ f => σ.injective.eq_iff.trans (g f)
  have b := check a
  rw [same] at b
  exact ⟨n,(all n k).resolve_right (fun k => k _ b.1 _ b.2),e⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.HexLayer
