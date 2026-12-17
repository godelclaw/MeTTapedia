import Mettapedia.Combinatorics.WitnessRigidity.ProbeSaturation

/-!
# Least fixed probes for support and signed recovery

Fix a nonzero leading coefficient and a radius at least two. The
support already forces all the observations needed for signed recovery.
The effective radius saturates at the pivot size, with a small exception
at a two-site pivot.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable {D : Finset ι} {a b : ℕ}
variable {r B : ℕ}

def effective (m r : ℕ) := min r (max 3 m)

def exact_probes (D : Finset ι) (r : ℕ) := layers D (effective Dᶜ.card r) 1

theorem required_signed (h : T ∈ exact_probes D r) (pos : 2 ≤ r)
    (floor : FloorBound Dᶜ.card B r) : Separates D T B := by
  obtain ⟨ne,a,b,c⟩ := layers_mem.mp h
  unfold effective at a
  by_cases top : D.card ≤ T.card
  · exact affine_pair (mem_union_left _ (layers_mem.mpr ⟨ne,by omega,b,by omega⟩)) pos floor
  by_cases tiny : (D \ T).card ≤ 2
  · exact affine_pair (mem_union_right _ (requested_iff.mpr ⟨ne,tiny,b,c⟩)) pos floor
  exact late_pair (by omega) (by omega) (by omega) floor (by omega)

theorem exact_recovery (p : Sparse D r f) (q : Sparse D r g) (pos : 2 ≤ r)
    (lead : coefficient f D = coefficient g D)
    (read : ∀ T ∈ exact_probes D r, coefficient f T = coefficient g T) : f = g := by
  by_cases s : r ≤ max 3 Dᶜ.card
  · exact signed_recovery p q pos lead (by simpa only [exact_probes,effective,min_eq_left s] using read)
  by_cases big : 3 ≤ Dᶜ.card
  · have eq : effective Dᶜ.card r = Dᶜ.card := by unfold effective; omega
    unfold exact_probes at read
    rw [eq] at read
    have d := local_data p.pivot q.pivot lead read
    have h := d.saturated p.pivot q.pivot big p.bound.twice q.bound.twice
    funext x
    exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (congrFun h x)
  apply signed_recovery p q pos lead
  intro T ht
  have cap := overlap D T
  have ct := sizes D T
  apply read
  obtain ⟨n,a,b,c⟩ := layers_mem.mp ht
  exact layers_mem.mpr ⟨n,by unfold effective; omega,b,c⟩

theorem exact_card (D : Finset ι) (r : ℕ) :
    (exact_probes D r).card =
      volume_between D.card (Dᶜ.card+1) 1 (effective Dᶜ.card r) := layers_card ..

def Fixes (D : Finset ι) (B : ℕ) (Q : Finset (Finset ι)) :=
  ∀ f g : Finset ι → F, DegreeLE f D.card → DegreeLE g D.card → coefficient f D ≠ 0 →
    coefficient f D = coefficient g D → weight f ≤ B → weight g ≤ B →
    (∀ T ∈ Q, coefficient f T = coefficient g T) → f = g

def Identifies (D : Finset ι) (B : ℕ) (Q : Finset (Finset ι)) :=
  ∀ f g, Capped D B f → Capped D B g →
    (∀ T ∈ Q, coefficient f T = coefficient g T) → models f = models g

structure Least (D : Finset ι) (B : ℕ) (P : Finset (Finset ι)) : Prop where
  sufficient : Fixes D B P
  needed : ∀ T ∈ P, Separates D T B

variable {P Q : Finset (Finset ι)}

omit [DecidableEq ι] in
theorem Fixes.support (ok : Fixes D B P) : Identifies D B P := by
  intro f g p q e
  exact congrArg models (ok _ _ p.1 q.1 (by rw [p.2.1]; decide)
    (p.2.1.trans q.2.1.symm) p.2.2 q.2.2 e)

theorem Least.support (ok : Least D B P) : Identifies D B Q ↔ P ⊆ Q := by
  constructor
  · intro test T h
    obtain ⟨f,g,p,q,n,e⟩ := ok.needed T h
    by_contra no
    exact n (test _ _ p q fun S a => e S (fun u => no (u.symm ▸ a)))
  exact fun sub _ _ p q e => ok.sufficient.support _ _ p q fun T a => e T (sub a)

theorem Least.signed (ok : Least D B P) : Fixes D B Q ↔ P ⊆ Q := by
  refine ⟨fun h => ok.support.mp h.support,?_⟩
  exact fun sub _ _ a b c d w z h =>
    ok.sufficient _ _ a b c d w z fun T t => h T (sub t)

theorem least_signed (pos : 2 ≤ r) (floor : FloorBound Dᶜ.card B r)
    (ceil : Below B Dᶜ.card r) : Least D B (exact_probes D r) := by
  refine ⟨?_,fun _ h => required_signed h pos floor⟩
  intro f g a b c d w z e
  have sm (n : ℕ) (le : n ≤ B) : Below n Dᶜ.card r := by
    have := Nat.mul_le_mul_left (2^r) le
    unfold Below at *
    omega
  exact exact_recovery ⟨a,c,sm _ w⟩ ⟨b,by rwa [← d],sm _ z⟩ pos d e

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
