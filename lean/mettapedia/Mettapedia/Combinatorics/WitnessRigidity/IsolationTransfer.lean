import Mettapedia.Combinatorics.WitnessRigidity.IsolationTable

/-!
# A transfer theorem for exact-one selectors on satisfiable encodings
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Isolation
open Finset CrossRead ProbeProjection LabelCover SkipProgram SkipLaw SkipHosts
open scoped Classical

noncomputable section

variable {I Q : Type} {J K L Y : Type*}

/-- The program is required to work only for well-formed satisfiable inputs.
The query and transition maps can depend on the entire list of filters. -/
def Solves (M : Machine J Q) (out : Q → K) (dom : Bits J → Prop)
    (sat : Bits J → Y → Prop) (F : K → Finset Y) (r : ℕ) :=
  ∀ z, dom z → (∃ y, sat z y) → Selects M out z (Success (sat z) F) r

theorem Solves.valid {M : Machine J Q} {out : Q → K} {dom : Bits J → Prop}
    {sat : Bits J → Y → Prop} {F : K → Finset Y} {r : ℕ}
    (hs : Solves M out dom sat F r) (z : Bits J) (hz : dom z)
    (hy : ∃ y, sat z y) : ∃ k, Success (sat z) F k := by
  obtain ⟨_,u,_,hu,_⟩ := hs z hz hy
  exact ⟨out u,hu⟩

variable [Fintype I] [Fintype Q] [Fintype J]
variable {D b : ℕ} {G : I → I → Prop} {T : I → Finset L}
variable {M : Machine J Q} {out : Q → K} {dom : Bits J → Prop}

theorem instance_lower {sat : Bits J → Y → Prop} {F : K → Finset Y}
    {g : Y → L} {d : Y} {p : Wiring I J}
    (hg : Hard D G) (ht : Represents T (Legal G)) (hc : Complete g F d)
    (hp : ∀ x, dom (p.bit x) ∧ sat (p.bit x) = extend d g (Enabled T x))
    (hr : b + p.duplicates univ ≤ Fintype.card I / 10000)
    (hs : Solves M out dom sat F b) :
    2^(Fintype.card I / D) ≤ Fintype.card Q := by
  refine hard_selector (out := out) (yes := fun k => d ∈ F k)
    (ok := fun x => Success (sat (p.bit x)) F) (M := M) hg ?_ ?_ hr
  · intro x k h
    rw [(hp x).2] at h
    exact (decode hc h).trans (ht x).symm
  · intro x
    apply hs _ (hp x).1
    rw [(hp x).2]
    exact ⟨d,Or.inl rfl⟩

variable [Fintype Y] [AddCommGroup L]

/-- Every setting of coefficients and deletion fits the same domain.
This keeps the input dimensions fixed before the filters are chosen. -/
def Encodes (T : I → Finset L) (dom : Bits J → Prop)
    (sat : Bits J → Bits Y → Prop) :=
  ∀ (w : Seed Y L) (d : Bits Y), ∃ p : Wiring I J, p.Separate univ ∧
    ∀ x, dom (p.bit x) ∧ sat (p.bit x) = extend d (label w) (Enabled T x)

variable [Fintype K] [Fintype L] {sat : Bits J → Bits Y → Prop}

theorem selection_lower (hg : Hard D G) (ht : Represents T (Legal G))
    (he : Encodes T dom sat) (hq : 2 ≤ Fintype.card L) (F : K → Finset (Bits Y))
    (hsize : Fintype.card K * Fintype.card L * (Fintype.card L - 1) < 2^Fintype.card Y)
    (hs : Solves M out dom sat F (Fintype.card I / 10000)) :
    2^(Fintype.card I / D) ≤ Fintype.card Q := by
  obtain ⟨w,d,hc⟩ := affine_complete F hq hsize
  obtain ⟨p,hp,hw⟩ := he w d
  exact instance_lower hg ht hc hw (by rw [(p.duplicates_zero univ).mpr hp,Nat.add_zero]) hs

end

end Mettapedia.Combinatorics.WitnessRigidity.Isolation
