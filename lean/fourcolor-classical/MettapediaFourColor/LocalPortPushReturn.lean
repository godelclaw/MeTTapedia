import MettapediaFourColor.LocalPortPushChart
import MettapediaFourColor.LocalPortReturn

/-!
# A directed rotation at the locked opening

The two exchanges below preserve the original mark. They yield a
field that still cannot finish by four-port exchanges. Read it on
the actual face labels, rotate three names on four faces and take
differences back on the same cubic graph. The last move uses a
different relation from a two-colour component exchange.
-/
namespace FourColor.Augment.Local.ReturnMap.Turn
open SimpleGraph Mettapedia.GraphTheory.FourColor Slots Port Dual Dual.Moment
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private def stages : Fin 3 → ℕ :=
  ![0x9ede769f6d9b6ded9b6ed7ade79e76e679dee5ee6ddb66ed6f69e77b67ad6db6ed9e779ef39ce7,
    0x9ede769f6d9b6ded9b6ed7addb6db9da79dee6de6ddb66de6f99e7b79b5e9e79de6dbb6df36cdb,
    0xdb9b67da79de79b9de7b97b99f69ed9f6d9bb79b799e779b7adda7e79b5e9f6d9b79ee6df2789e]
private def names : Fin 2 → ℕ :=
  ![0x4104104104104104104104100000000104104004104104004004100000000000000000000c0040,
    0x1000040000000000000000000000000040041041000000000040c0040]
private def depths : Fin 2 → ℕ :=
  ![0x10534c30b2061c308e34204b2ca10a24a24a1c82091050c7183040107243205182146042001000,
    0x61968a6c972181148f39010b3430cc1087477c57865e25a48d54c55060811c2966a299c0001000]

private def atStage (t : Fin 3) := swatch (N := 52) (stages t)
private def fixed (t : Fin 2) := tone (![3,1] t)
private def root (_ : Fin 2) : V := 0
private def tag (t : Fin 2) := index (N := 52) (names t)
private def depth (t : Fin 2) := six (N := 52) (depths t)

def before (i : Fin 28) : Ink := tone (0x6df092b3294d2c >>> (2*i.val))
def chosen (i : Fin 28) : Prop := Nat.testBit 0x47 i.val = true
instance (i) : Decidable (chosen i) := by unfold chosen; infer_instance

def turn : Ink ≃ Ink where
  toFun x := if x = 0 then red else if x = red then purple else if x = purple then 0 else blue
  invFun x := if x = 0 then purple else if x = red then 0 else if x = purple then red else blue
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

theorem off : ∀ d, label d ≠ label (chart.flip d) := by decide +kernel
theorem coherent : ∀ d, label (chart.spin (chart.flip d)) = label d := by decide +kernel

abbrev dual := chart.contacts label off

/-- Check each incident edge at its surviving cubic endpoint. -/
def ReadsFaces (h : Sym2 V → Ink) :=
  ∀ i, Interior 1 3 i → ∀ t,
    h s(i,chart.port i t) = before (label (i,t)) + before (label (chart.flip (i,t)))

theorem exchanges : ∃ h, Port.Walk graph 1 3 (duet (M 0) (M 1)) h ∧ ReadsFaces h := by
  have show0 : Shows chart 1 3 (duet (M 0) (M 1)) (atStage 0) := by
    apply Port.initial (valid 0) (valid 1)
    decide +kernel
  have ready : ∀ t, fixed t ≠ 0 ∧ Interior 1 3 (root t) := by decide +kernel
  have parts : ∀ t : Fin 2, Port.Partition chart 1 3 (atStage t.castSucc)
      (fixed t) (tag t) (depth t) := by
    unfold Port.Partition
    decide +kernel
  have next : ∀ t : Fin 2, Update 1 3 (atStage t.castSucc) (atStage t.succ)
      (fixed t) (root t) (tag t) := by
    unfold Update
    decide +kernel
  obtain ⟨_,walk,display⟩ := Port.trace atStage fixed root tag depth
    (paired.flow geometry).toSingle show0 ready parts next
  have reads : ∀ i, Interior 1 3 i → ∀ t, atStage (Fin.last 2) i t =
      before (label (i,t)) + before (label (chart.flip (i,t))) := by decide +kernel
  exact ⟨_,walk,fun i h t => (display i h t).trans (reads i h t)⟩

theorem marked : Defect dual 0 3 before := by
  have all : ∀ d, before (label d) = before (label (chart.flip d)) →
      (label d = 0 ∧ label (chart.flip d) = 3) ∨
      (label d = 3 ∧ label (chart.flip d) = 0) := by decide +kernel
  refine ⟨by decide +kernel,?_⟩
  rintro i j ⟨d,rfl,rfl⟩
  exact all d

noncomputable def after (i : Fin 28) : Ink := if chosen i then turn (before i) else before i

theorem restored : Vertex.Proper dual after := by
  have closed : ∀ d, chosen (label d) → turn (before (label d)) = before (label (chart.flip d)) →
      chosen (label (chart.flip d)) := by decide +kernel
  have r := Push.region marked turn (S := chosen) (by decide +kernel) (by decide +kernel)
    (by rintro i j h ⟨d,rfl,rfl⟩; exact closed d h)
  have h : after = fun i =>
      @ite Ink (chosen i) (Classical.propDecidable _) (turn (before i)) (before i) := by
    funext i
    by_cases e : chosen i <;> simp [after,e]
  rw [h]
  exact r

theorem from_locked :
    (∃ h, Port.Walk graph 1 3 (duet (M 0) (M 1)) h ∧ Port.Locked graph 1 3 h ∧
      ReadsFaces h) ∧ Vertex.Proper dual after ∧ TaitColorable graph := by
  obtain ⟨h,walk,read⟩ := exchanges
  exact ⟨⟨h,walk,trapped.along walk,read⟩,restored,
    chart.paint_faces label coherent off spherical geometry restored⟩

end FourColor.Augment.Local.ReturnMap.Turn
