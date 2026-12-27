import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalMoves

/-!
# Forgetting the order in a list of marked vertices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
open Finset LocalDistribution
open scoped Classical

variable {V A M : Type*} [Fintype V] [DecidableEq V] [Fintype A] [AddCommGroup M]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → M}

noncomputable section

variable {F : Visible V} {p q : Data V A M}
variable {H : Visible V} {u v : (V → A) → M} {e : V → A}

namespace Sample

abbrev Row (V A : Type*) (k : ℕ) := (Fin k → V) × (Fin k → A)
abbrev Scope (V : Type*) (k : ℕ) := {s : Finset V // s.card = k}

variable {k : ℕ} {u : Row V A k} {i : Scope V k} {P : Fin k → Prop}

def index (i : Scope V k) (u : Row V A k) : Scope V k :=
  if h : Function.Injective u.1 then
    ⟨univ.image u.1,by rw [card_image_of_injective _ h,card_univ,Fintype.card_fin]⟩
  else i

def check (P : Fin k → Prop) (u : Row V A k) (a : V → A) :=
  Function.Injective u.1 ∧ ∀ j, P j → a (u.1 j) = u.2 j

def Hit (P : Fin k → Prop) (u t : Row V A k) :=
  ∀ j, ∃ l, u.1 j = t.1 l ∧ (¬ P j ∨ u.2 j = t.2 l)

omit [Fintype V] [Fintype A] in
theorem value (i : Scope V k) (hu : Function.Injective u.1) :
    (index i u).val = univ.image u.1 := by simp [index,hu]

omit [Fintype V] [Fintype A] in
theorem check_local (P : Fin k → Prop) (i : Scope V k) (u : Row V A k) (a b : V → A)
    (h : Agrees (index i u).val a b) : check P u a ↔ check P u b := by
  by_cases hu : Function.Injective u.1
  · rw [value i hu] at h
    have e (j) : a (u.1 j) = b (u.1 j) := h _ (mem_image_of_mem u.1 (mem_univ j))
    simp only [check,e]
  · simp [check,hu]

omit [Fintype V] [Fintype A] in
theorem enumerate_scope (s : Scope V k) :
    ∃ r : Fin k → V, Function.Injective r ∧ univ.image r = s.val := by
  let e : Fin k ≃ s.val := Fintype.equivOfCardEq (by simp [s.property])
  refine ⟨fun j => (e j).val,fun _ _ h => e.injective (Subtype.ext h),?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact (e j).property
  · intro hx
    obtain ⟨j,h⟩ := e.surjective ⟨x,hx⟩
    exact mem_image.mpr ⟨j,mem_univ _,congrArg Subtype.val h⟩

omit [Fintype V] [Fintype A] in
theorem hits_iff (i s : Scope V k) (a : V → A) {r : Fin k → V}
    (hr : univ.image r = s.val) (hu : Function.Injective u.1) :
    hits (index i) (check P) u s a ↔ Hit P u (r,fun j => a (r j)) := by
  constructor
  · rintro ⟨hi,_,hp⟩ j
    have h : u.1 j ∈ univ.image r := by
      rw [hr,← hi,value _ hu]
      exact mem_image_of_mem u.1 (mem_univ _)
    obtain ⟨l,_,hl⟩ := mem_image.mp h
    refine ⟨l,hl.symm,or_iff_not_imp_left.mpr ?_⟩
    intro hn
    exact (hp j (not_not.mp hn)).symm.trans (congrArg a hl.symm)
  · intro hh
    refine ⟨Subtype.ext (eq_of_subset_of_card_le ?_ (by rw [s.property,(index i u).property])),hu,?_⟩
    · rw [value _ hu,← hr]
      intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      obtain ⟨l,hl,_⟩ := hh j
      exact mem_image.mpr ⟨l,mem_univ _,hl.symm⟩
    · intro j hj
      obtain ⟨l,hl,h⟩ := hh j
      exact (congrArg a hl).trans (h.resolve_left (not_not.mpr hj)).symm

end Sample

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
