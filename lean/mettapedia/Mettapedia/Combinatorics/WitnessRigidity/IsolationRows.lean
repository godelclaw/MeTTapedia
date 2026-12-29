import Mettapedia.Combinatorics.WitnessRigidity.IsolationTable
import Mettapedia.Combinatorics.WitnessRigidity.IsolationPrincipal

/-!
# Canonical incidence rows for every finitely generated monotone predicate
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Isolation
open Finset CrossRead LabelCover
open scoped Classical

noncomputable section

variable {I L Y K : Type*} {s : Finset (Bits I)} {T : I → Finset L}

def Proper (s : Finset (Bits I)) := ¬ generates s (fun _ => false)

def rows (s : Finset (Bits I)) (i : I) := univ.filter (fun a : ↥(basis s) => a.val i = true)

theorem mem_rows (i : I) (a : ↥(basis s)) : a ∈ rows s i ↔ a.val i = true := by
  simp [rows]

theorem bit_order {x z : Bits I} : x ≤ z ↔ ∀ i, x i = true → z i = true := by
  refine ⟨fun h i hi => ?_,fun h i => ?_⟩
  · have hh := h i
    cases e : z i <;> simp_all
    exact (by decide : ¬ true ≤ false) hh
  · cases e : x i
    · simp
    · simp [h i e]

theorem rows_enabled (hp : Proper s) (x : Bits I) (a : ↥(basis s)) :
    Enabled (rows s) x a ↔ a.val ≤ x := by
  simp only [Enabled,mem_rows,bit_order]
  refine and_iff_right ?_
  by_contra hn
  exact hp ⟨a.val,basis_subset s a.property,bit_order.mpr
    (fun i hi => False.elim (hn ⟨i,hi⟩))⟩

theorem rows_represent (hp : Proper s) :
    Represents (rows s) (fun x => ¬ generates s x) := by
  intro x
  simp only [generators_iff,rows_enabled hp]

theorem incidence_support (ht : Represents T (fun x => ¬ generates s x)) (d : Y) (g : Y → L) :
    Supported s (fun x => extend d g (Enabled T x)) d := by
  refine ⟨fun _ => Or.inl rfl,?_,?_⟩
  · intro x y hy he
    exact Classical.byContradiction fun hn => (ht x).mp hn ⟨_,Or.resolve_left he hy⟩
  intro y hy x z hx hz
  have ha := Or.resolve_left hx hy
  have hb := Or.resolve_left hz hy
  refine ⟨x ⊓ z,inf_le_left,inf_le_right,Or.inr ⟨ha.1,fun i hi => ?_⟩⟩
  simp [Pi.inf_apply,ha.2 i hi,hb.2 i hi]

end

end Mettapedia.Combinatorics.WitnessRigidity.Isolation
