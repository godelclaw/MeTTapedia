import Mettapedia.Computability.PNP.PNPv13JointSupport
import Mettapedia.Computability.PNP.PNPv13JointReveal

/-!
# The original annotations are insufficient at every scale
-/

noncomputable section
namespace Mettapedia.Computability.PNP.V13Support

open Finset V13Joint Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical
set_option autoImplicit false

variable {m t : ℕ}

variable {s : Mask} {j : Index t} {b : ℝ} {coherent : Prop}
variable {Γ : V13FiniteCoupling (Sample m t)}

def Fits (s : Mask) (m : ℕ) (j : Index t) (b : ℝ) (coherent : Prop)
    (Γ : V13FiniteCoupling (Sample m t)) :=
  Valid (E := model s) (θ := ()) (m := m) (t := t) j b coherent Γ

def realize (u : Prefix m) (t : ℕ) : Sample m t :=
  ⟨false,fun i => (u.quotientObservation i).getD false,
    fun i => (u.gaugeObservation i).getD false,
    fun i => (u.bufferObservation i).getD false,fun _ => false⟩

theorem consistent (u : Prefix m) (t : ℕ) :
    v13M4ConcretePrefixConsistent u (realize u t) := by
  refine ⟨?_,?_,?_⟩ <;> intro i b h <;> simp [realize,h]

theorem necessary (h : Fits s m j b coherent Γ) (he : s (blank m) = ∅) : Covers s m := by
  intro u i hi
  have hx : 0 < (v13UniformFiniteLaw (Sample m t)).mass (realize u t) := by
    change 0 < 1 / (Fintype.card (Sample m t) : ℝ)
    positivity
  have hv : ∀ y : Sample m t, v13M4ConcretePrefixConsistent (blank m) y := by
    simp [v13M4ConcretePrefixConsistent,blank]
  have hr : ∀ z : Sample m t, v13M4ConcretePrefixConsistent u z → z.g i = (realize u t).g i := by
    intro z hz
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp
      ((v13M4Concrete_mem_observedSupport u.gaugeObservation i).mp hi)
    exact (hz.1 i a ha).trans ((consistent u t).1 i a ha).symm
  have hn : i ∉ s (blank m) := by rw [he]; simp
  exact Valid.revealed (E := model s) (θ := ()) (m := m) (t := t) (j := j)
    (u := u) (v := blank m) (x := realize u t) (i := i)
    h hx rfl (consistent u t) hv hn hr

theorem uncovered (m : ℕ) : ¬ Covers reported m := by
  let u : Prefix m := { blank m with gaugeObservation := fun _ => some false }
  intro h
  have hi : (0 : Site m) ∈ raw u := by simp [raw,u]
  exact notMem_empty _ (h u hi)

theorem original : ¬ Valid (E := V13M4ConcreteE) (θ := ()) (m := m) (t := t) j b coherent Γ :=
  fun h => uncovered m (necessary (s := reported) (j := j) (b := b) (coherent := coherent)
    (Γ := Γ) h rfl)

theorem no_original_record : IsEmpty
    (V13D48CompatibleCouplings V13M4ConcreteE V13M4ConcreteG V13M4ConcreteC) := by
  constructor
  intro D
  exact original (m := 0) (t := 0) (j := 0)
    (extract (θ := ()) (m := 0) (t := 0) D (coherent := False) False.elim (0 : Index 0))

end Mettapedia.Computability.PNP.V13Support
