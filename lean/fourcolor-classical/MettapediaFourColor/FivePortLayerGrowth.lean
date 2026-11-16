import MettapediaFourColor.FivePortLayerTransport

/-!
# Alternating cycle layers increase order-independent joint support

Any five input word types supply at least eight output types on an
alternating ten-cycle. Every relation entry retains one complete field
for both observations. No condition on the cyclic input type positions
is needed for this stronger cardinality invariant.
-/
namespace FourColor.FivePortLayerGrowth

open FivePortJointSupport (Kind)
open FivePortLayerReflection (decode encode reach)

private theorem checked : ∀ mask : Fin 1024,
    mask.val = 341 ∨ mask.val = 682 →
    ∀ support : Fin 1024, 5 ≤ FivePortLayerCode.count support.val →
      8 ≤ FivePortLayerCode.count
        (FivePortLayerCode.image (FivePortLayerCode.rows mask.val) support.val) := by
  decide +kernel

private theorem count_low : ∀ value : Fin 1024,
    FivePortLayerCode.count value.val = (decode value.val).card := by decide +kernel

theorem count_decode (value : Nat) : FivePortLayerCode.count value = (decode value).card := by
  have result := count_low ⟨value % 2^10,Nat.mod_lt _ (by decide)⟩
  simpa only [FivePortLayerReflection.count_mod,FivePortLayerReflection.decode_mod] using result

theorem growth (mask : Fin 1024) (alternating : mask.val = 341 ∨ mask.val = 682)
    (support : Finset Kind) (many : 5 ≤ support.card) :
    8 ≤ (reach mask.val support).card := by
  have codec := FivePortLayerReflection.encode_codec support
  have bound := checked mask alternating ⟨encode support,codec.1⟩ (by rwa [codec.2.2])
  have image := FivePortLayerReflection.image_decode mask.val (encode support)
  rw [codec.2.1] at image
  rw [count_decode,image] at bound
  exact bound

end FourColor.FivePortLayerGrowth
