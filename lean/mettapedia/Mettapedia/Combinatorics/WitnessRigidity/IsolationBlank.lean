import Mettapedia.Combinatorics.WitnessRigidity.IsolationMinimal

/-!
# Inactive palette entries and a canonical incidence table
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Isolation
open Finset CrossRead LabelCover
open scoped Classical

noncomputable section

variable {I L Y K : Type*} {s : Finset (Bits I)} {T : I → Finset L}

def blanks (T : I → Finset L) := fun i => (T i).map Function.Embedding.some

theorem inactive (T : I → Finset L) (x : Bits I) : ¬ Enabled (blanks T) x none := by
  simp [Enabled,blanks]

theorem active (T : I → Finset L) (x : Bits I) (a : L) :
    Enabled (blanks T) x (some a) ↔ Enabled T x a := by
  simp [Enabled,blanks]

theorem Represents.blanks {P : Bits I → Prop} (ht : Represents T P) :
    Represents (blanks T) P := by
  intro x
  rw [ht]
  apply not_congr
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨some a,(active _ _ _).mpr ha⟩
  rintro ⟨_|a,ha⟩
  · exact (inactive _ _ ha).elim
  exact ⟨a,(active _ _ _).mp ha⟩

theorem table_principal (hp : Proper s) (d : Y) (g : Y → Option ↥(basis s)) (x : Bits I) :
    extend d g (Enabled (blanks (rows s)) x) = principal s d g x := by
  funext y
  apply propext
  cases h : g y <;> simp [extend,principal,h,inactive,active,rows_enabled hp]

theorem blanks_decode {g : Y → Option L} {d : Y} {F : K → Finset Y}
    {P : Bits I → Prop} (ht : Represents T P) (hg : Spans g F d)
    {x : Bits I} {k : K} (hk : Success (extend d g (Enabled (blanks T) x)) F k) :
    d ∈ F k ↔ P x := by
  constructor
  · intro hd
    apply (ht x).mpr
    rintro ⟨a,ha⟩
    obtain ⟨y,hy,hn,he⟩ := hg k hd a
    exact (shared_success (d := d) (Or.inl rfl) hd).mp hk
      ⟨y,hy,hn,Or.inr (by rw [he,active];exact ha)⟩
  intro hp
  exact (alone_success (extend_alone d g ((ht.blanks x).mp hp)) F k).mp hk

end

end Mettapedia.Combinatorics.WitnessRigidity.Isolation
