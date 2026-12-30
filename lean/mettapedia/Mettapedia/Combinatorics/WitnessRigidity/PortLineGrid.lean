import Mettapedia.Combinatorics.WitnessRigidity.PortLineStatic

/-!
# A single physical sign per vertex and center-independent auxiliaries
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PortLine
open Finset CrossRead SkipLaw SkipTrace SkipEdge SkipLoad RereadGap TripleCNF
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I : Type} {m : ℕ} {s : Slots I I m}

variable {z : Bits (Site I m)} {i : I} {a b : Bool}

variable {d y : I → Byte} {x : Bits I}

abbrev Body (I : Type) (m : ℕ) := Static I m ⊕ (I × Addr)

def condition (s : Slots I I m) (d : I → Byte) (u : I × Addr) : Row (Site I m) :=
  let t := (bitAt u.1 u.2, d u.1 u.2)
  triple t (prefixAt u.1 u.2 (Fin.last m), !(scan s d u.1 u.2)) t

def base (s : Slots I I m) (d : I → Byte) : Grid (Site I m) (Body I m) :=
  Sum.elim (gates s) (condition s d)

def pin (d : I → Byte) (i : I) : Lit (Site I m) := (byteAt i (d i),true)

def grid (s : Slots I I m) (d : I → Byte) (x : Bits I) :=
  TripleCNF.append (base s d) none (pin d) x

theorem condition_iff (s : Slots I I m) (d y : I → Byte) :
    models (condition s d) (wire s y) ↔ Checked s d y := by
  rw [models,Prod.forall,Checked]
  refine forall_congr' (fun i => forall_congr' fun a => ?_)
  rw [condition,triple_iff]
  change y i a = d i a ∨ scan s y i a = !(scan s d i a) ∨ y i a = d i a ↔ _
  rw [Bool.eq_not_iff]
  tauto

theorem base_iff (s : Slots I I m) (d : I → Byte) (z : Bits (Site I m)) :
    models (base s d) z ↔ models (gates s) z ∧ models (condition s d) z := by
  simp only [models,base,Sum.forall,Sum.elim_inl,Sum.elim_inr]

theorem top (h : models (base s d) z) : z none = true :=
  ((gates_iff ..).mp ((base_iff ..).mp h).1).1.1

theorem models_iff (s : Slots I I m) (d : I → Byte) (x : Bits I) (z : Bits (Site I m)) :
    models (grid s d x) z ↔ observed (feasible s) (wire s) d x z := by
  rw [grid,append_iff _ _ _ _ _ top,base_iff,static_iff]
  constructor
  · rintro ⟨⟨⟨y,rfl,_⟩,hh⟩,hp⟩
    refine ⟨y,⟨fun i hi => ?_,(condition_iff ..).mp hh⟩,rfl⟩
    exact (byte_eq (wire_decodes s y) i (d i)).mp (hp i hi)
  rintro ⟨y,⟨hl,hh⟩,rfl⟩
  exact ⟨⟨⟨y,rfl,fun _ he => wire_injective s he⟩,(condition_iff ..).mpr hh⟩,
    fun i hi => (byte_eq (wire_decodes s y) i (d i)).mpr (hl i hi)⟩

theorem satisfiable (s : Slots I I m) (d : I → Byte) (x : Bits I) :
    models (grid s d x) (wire s d) := by
  rw [models_iff]
  exact ⟨d,⟨fun _ _ => rfl,fun _ _ h => (h rfl).elim⟩,rfl⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PortLine
