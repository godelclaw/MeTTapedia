import Mettapedia.Combinatorics.WitnessRigidity.ObservationBits

/-!
# Width of an exact polynomial decoder

States form an arbitrary type X. An encoding is injective, and all
specified readings must be reproducible by polynomials of bounded
degree in its bits. The decoder only has to be right on the image.
The reverse direction and the test for the image have separate costs.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity.Observation

variable {X Y ι J K : Type*} [Field K]
  {V W : Set (X → K)} {p : X → Finset ι} {d e k m : ℕ}

structure Decodes [DecidableEq ι] (V : Set (X → K)) (p : X → Finset ι) (d : ℕ) : Prop where
  inj : Function.Injective p
  read : ∀ f ∈ V, f ∈ power (bits K p) d

def EncodesAt [DecidableEq ι] (V : Set (X → K)) (p : X → Finset ι) (d : ℕ) :=
  ∀ i, (fun x => bit K i (p x)) ∈ power V d

def ValidAt [Fintype ι] [DecidableEq ι] (K : Type*) [Field K] (p : X → Finset ι) (d : ℕ) :=
  ∃ g : Finset ι → K, DegreeLE g d ∧ ∀ z, g z ≠ 0 ↔ z ∈ Set.range p

def CanDecode (V : Set (X → K)) (d k : ℕ) : Prop :=
  ∃ q : X → Finset (Fin k), Decodes V q d

/-- Infinity records impossibility, including for nonconstant outputs
at degree zero. -/
noncomputable def width (V : Set (X → K)) (d : ℕ) : ℕ∞ := by
  classical
  exact if h : ∃ k, CanDecode V d k then ↑(Nat.find h) else ⊤

theorem width_eq : width V d = k ↔ IsLeast {j | CanDecode V d j} k := by
  classical
  unfold width
  split
  · rename_i h
    rw [ENat.natCast_inj]
    exact ⟨fun e => e ▸ (show IsLeast {j | CanDecode V d j} (Nat.find h)
      from ⟨Nat.find_spec h,fun _ hj => Nat.find_min' h hj⟩),
      fun ⟨a,b⟩ => le_antisymm (Nat.find_min' h a) (b (Nat.find_spec h))⟩
  · rename_i h
    exact iff_of_false (Ne.symm (ENat.natCast_ne_top _)) fun a => h ⟨_,a.1⟩

theorem width_top : width V d = ⊤ ↔ ¬∃ k, CanDecode V d k := by
  classical
  unfold width
  split <;> simp_all

variable [DecidableEq ι]

theorem Decodes.polynomials [Fintype ι] (h : Decodes V p d) {f} (hf : f ∈ V) :
    ∃ g : Finset ι → K, DegreeLE g d ∧ ∀ x, f x = g (p x) := by
  obtain ⟨g,c,u⟩ := power_bits.mp (h.read f hf)
  exact ⟨g,c.degree,u⟩

theorem Decodes.restrict (h : Decodes V p d) (r : Y → X) (hr : Function.Injective r) :
    Decodes ((fun f => f ∘ r) '' V) (p ∘ r) d := by
  refine ⟨h.inj.comp hr,?_⟩
  rintro _ ⟨f,hf,rfl⟩
  have v := pullback (W := bits K (p ∘ r)) (e := 1) r (by
    rintro _ ⟨i,rfl⟩
    exact read_bit K _ i) (h.read f hf)
  rwa [mul_one] at v

/-- Any observation of degree k in the original readings pulls back
to degree k*d on the code. -/
theorem Decodes.power_le (h : Decodes V p d) (k : ℕ) :
    power V k ≤ power (bits K p) (k*d) :=
  fun _ hf => pullback id h.read hf

theorem Decodes.compose [DecidableEq J] {q : X → Finset J} (h : Decodes V p d)
    (u : Decodes (bits K p) q e) : Decodes V q (d*e) :=
  ⟨u.inj, fun f hf => u.power_le d (h.read f hf)⟩

theorem Decodes.mono (h : Decodes V p d) (le : d ≤ e) : Decodes V p e :=
  ⟨h.inj,fun f hf => power_mono le (h.read f hf)⟩

theorem Decodes.can [Fintype ι] (h : Decodes V p d) : CanDecode V d (Fintype.card ι) := by
  let a := Fintype.equivFin ι
  let q := fun x => (p x).map a.toEmbedding
  have e : Decodes (bits K p) q 1 := by
    refine ⟨(map_injective _).comp h.inj, ?_⟩
    rintro _ ⟨i,rfl⟩
    simpa [q,bit] using read_bit K q (a i)
  exact ⟨q, by simpa using h.compose e⟩

theorem CanDecode.card [Fintype X] (h : CanDecode V d k) : Fintype.card X ≤ 2^k := by
  obtain ⟨q,hq⟩ := h
  simpa [Fintype.card_finset] using Fintype.card_le_of_injective q hq.inj

/-- Arbitrary code assignment cannot avoid the logarithmic lower bound. -/
theorem optimum [Fintype X] (h : CanDecode V d (m+1)) (large : 2^m < Fintype.card X) :
    width V d = ↑(m+1 : ℕ) := by
  refine width_eq.mpr ⟨h,?_⟩
  intro j hj
  exact (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
    (large.trans_le (CanDecode.card hj))

theorem direct [Fintype ι] (K : Type*) [Field K] (h : Function.Injective p) :
    CanDecode (bits K p) 1 (Fintype.card ι) :=
  Decodes.can (p := p) ⟨h,fun _ hv => observe hv⟩

theorem Decodes.transfer [Fintype X] {f : X → K} (h : Decodes V p d)
    (cert : Detects (bits K p) f m) (cost : f ∈ power V k) : m ≤ k*d :=
  cert.lower (h.power_le k cost)

theorem EncodesAt.transfer [Fintype X] {f : X → K} (h : EncodesAt V p e)
    (cert : Detects V f m) (cost : f ∈ power (bits K p) k) : m ≤ k*e :=
  cert.lower (pullback (W := V) (e := e) id (by rintro _ ⟨i,rfl⟩; exact h i) cost)

end Mettapedia.Combinatorics.WitnessRigidity.Observation
