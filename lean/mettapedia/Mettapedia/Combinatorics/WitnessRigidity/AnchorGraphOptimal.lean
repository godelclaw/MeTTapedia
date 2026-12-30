import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphFrequency
import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphSandwich

/-!
# An exact optimum over all real positive semidefinite matrices in every power
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
open Finset CrossRead PortLine TripleCNF SkipLaw
open scoped Classical

noncomputable section

open scoped BigOperators

theorem walsh_sharp {I T M : Type*} [Fintype I] [Fintype T] [Fintype M]
    {p : T → Bits I} {w : T → ℤ} {R : Bits I → Bits I → Prop}
    {d : M → ℤ} {v : M → Bits I → ℤ} {o : M} {E : ℤ}
    (hn : ∀ m, 0 ≤ spectrum p w m)
    (hs : ∀ y z t, p t = add y z → R y z)
    (hd : Certificate (Opposite R) d v o E)
    (hm : 0 < value p w (origin I))
    (hb : (∑ t, w t) * d o = value p w (origin I) * E)
    (A : Type*) [Fintype A] :
    ∀ t : Fintype (A → Bits I), @Sharp _ t (Power A R) ((E : ℝ) ^ Fintype.card A) ((d o : ℝ) ^ Fintype.card A) := by
  let b : Fintype (A → Bits I) := inferInstance
  intro t
  rw [Subsingleton.elim t b]
  apply (certificate hn hs).sharp hd
  · exact mul_pos hm (by exact_mod_cast Fintype.card_pos)
  rw [spectrum_zero,mul_right_comm, hb,mul_right_comm]

namespace Eight

theorem optimum (A : Type*) [Fintype A] :
    Sharp (Power A Related) (14 ^ Fintype.card A) (3 ^ Fintype.card A) := by
  have he := walsh_sharp nonnegative support dual (by rw [mass];decide)
    (by rw [total,mass];rfl) A (inferInstance : Fintype (A → Plane))
  apply Sharp.reduce (k := (4 : ℝ)^Fintype.card A) _ (by positivity)
  rw [← mul_pow,← mul_pow]
  norm_num
  simpa [multiplicity] using he

end Eight

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
