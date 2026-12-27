import Mettapedia.Computability.PNP.PNPv13JointOrbits

/-!
# The exact support requirement and its least extensive correction
-/

noncomputable section
namespace Mettapedia.Computability.PNP.V13Support

open Finset V13Joint Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical
set_option autoImplicit false

variable {m t : ℕ}

variable {s : Mask} {j : Index t} {b : ℝ} {coherent : Prop}
variable {Γ : V13FiniteCoupling (Sample m t)}
variable {δ : V13M4ConcreteGaugeVector m}

theorem exact_at (he : s (blank m) = ∅) (hb : 0 ≤ b) (coherent : Prop) (j : Index t)
    (δ : V13M4ConcreteGaugeVector m) :
    Covers s m ↔ ∃ Γ, Fits s m j b coherent Γ ∧ aligned (exchange j δ) Γ := by
  refine ⟨?_,fun ⟨_,h,_⟩ => necessary h he⟩
  intro hc
  obtain ⟨Γ,h,ha⟩ := available j δ
  exact ⟨Γ,sufficient hc h ha hb coherent,ha⟩

abbrev Record (s : Mask) :=
  V13D48CompatibleCouplings (model s) (geometry s) (localData s)

def Strong (s : Mask) :=
  ∃ D : Record s, D.couplingLeakageBound = (fun _ _ _ => 0) ∧
    V13Definition7NeutralPairCoherence (model s) (geometry s) (localData s) D

theorem build (hc : ∀ m, Covers s m) : Strong s := by
  obtain ⟨D,hD,h⟩ := (record_iff (geometry s) (localData s) (coherent := True)
    (b := fun _ _ _ => 0) (fun _ _ _ => le_rfl)).mpr (by
      intro θ m t j
      cases θ
      obtain ⟨Γ,hΓ,ha⟩ := available (t := t) j (fun _ : Site m => false)
      exact ⟨Γ,sufficient (hc m) hΓ ha le_rfl True⟩)
  exact ⟨D,hD,h trivial⟩

theorem forced (he : ∀ m, s (blank m) = ∅) (D : Record s) (m : ℕ) : Covers s m := by
  let j : Index 0 := 0
  have hh := extract (θ := ()) (m := m) (t := 0) D (coherent := False) False.elim j
  exact necessary (s := s) (j := j) (b := D.couplingLeakageBound () m 0)
    (coherent := False) (Γ := D.coupling () m 0 j) hh (he m)

theorem exact_record (he : ∀ m, s (blank m) = ∅) :
    Nonempty (Record s) ↔ ∀ m, Covers s m :=
  ⟨fun ⟨D⟩ => forced he D,fun h => ⟨(build h).choose⟩⟩

theorem exact_strong (he : ∀ m, s (blank m) = ∅) :
    Strong s ↔ Nonempty (Record s) :=
  ⟨fun h => ⟨h.choose⟩,fun h => build ((exact_record he).mp h)⟩

theorem least :
    Strong closed ∧ (∀ m (u : Prefix m), v13M4ConcreteLegalPrefix u → closed u = reported u) ∧
      ∀ s : Mask, (∀ m (u : Prefix m), v13M4ConcreteLegalPrefix u → s u = reported u) →
      (∀ m (u : Prefix m), reported u ⊆ s u) → Nonempty (Record s) →
        ∀ m (u : Prefix m), closed u ⊆ s u := by
  refine ⟨build covers_closed,fun _ => legal,?_⟩
  rintro s hs hx ⟨D⟩ m u
  have he (k : ℕ) : s (blank k) = ∅ := hs k _ (blank_legal k)
  exact closed_le (forced he D m) u (hx m u)

end Mettapedia.Computability.PNP.V13Support
