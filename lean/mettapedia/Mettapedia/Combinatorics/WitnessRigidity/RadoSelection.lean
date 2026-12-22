import Mettapedia.Combinatorics.WitnessRigidity.RadoFix

/-!
# A linear transversal theorem with prescribed choices
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Rado
open scoped Classical
open Finset Module
variable {I V : Type*} {K : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [DecidableEq I]

variable [Fintype I] {A : I → Set V}

theorem Enough.partial_choice (h : Enough K A) (s : Finset I) :
    ∃ f : I → V, (∀ i ∈ s, f i ∈ A i) ∧
      Enough K (fun i => if i ∈ s then {f i} else A i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp, by simpa using h⟩
  | @insert i s n ih =>
    obtain ⟨f,u,a⟩ := ih
    obtain ⟨v,t,b⟩ := a.freeze i
    simp [n] at t
    refine ⟨Function.update f i v, ?_, ?_⟩
    · intro j w
      by_cases e : j = i
      · simpa [e] using t
      rw [Function.update_of_ne e]
      exact u _ ((mem_insert.mp w).resolve_left e)
    convert b using 1
    funext j
    by_cases e : j = i <;> simp [fix,e]

omit [DecidableEq I] [FiniteDimensional K V] in
theorem enough_single {f : I → V} (h : Enough K (fun i => {f i})) :
    LinearIndependent K f := by
  have h' := h univ
  rw [card_univ,size,hull] at h'
  have e : {v | ∃ i ∈ (univ : Finset I), v ∈ ({f i} : Set V)} = Set.range f := by
    ext x; simp [eq_comm]
  rw [e] at h'
  exact linearIndependent_iff_card_le_finrank_span.mpr h'

omit [DecidableEq I] [Fintype I] in
theorem necessary {f : I → V} (a : ∀ i, f i ∈ A i) (h : LinearIndependent K f) :
    Enough K A := by
  intro s
  have q := linearIndependent_iff_card_le_finrank_span.mp
    (h.comp (fun i : s => i.val) Subtype.val_injective)
  rw [Fintype.card_coe] at q
  exact q.trans (Submodule.finrank_mono (Submodule.span_le.mpr (by
    rintro v ⟨i,rfl⟩
    exact hull_mem K i.property (a i.val))))

omit [DecidableEq I] in
/-- Rado's theorem for finite families of sets of vectors. -/
theorem independent_iff :
    Enough K A ↔ ∃ f : I → V, (∀ i, f i ∈ A i) ∧ LinearIndependent K f := by
  constructor
  · intro h
    obtain ⟨f,u,a⟩ := h.partial_choice univ
    exact ⟨f,fun i => u i (mem_univ i),enough_single (by simpa using a)⟩
  rintro ⟨f,a,b⟩
  exact necessary a b

theorem Enough.compatible_iff (h : Enough K A) (i : I) :
    ∃ s : Finset I, i ∉ s ∧ size K A s = #s ∧ ∀ v ∈ A i,
      (∃ f : I → V, (∀ j, f j ∈ A j) ∧ LinearIndependent K f ∧ f i = v) ↔
      v ∉ hull K A s := by
  obtain ⟨s,n,t,l⟩ := h.largest i
  refine ⟨s,n,t,fun v u => ?_⟩
  rw [← h.fix_iff n t l,independent_iff]
  constructor
  · rintro ⟨f,a,b,c⟩
    refine ⟨f,fun j => ?_,b⟩
    by_cases z : j = i
    · simp [fix,z,c]
    simpa [fix,z] using a j
  rintro ⟨f,a,b⟩
  have e : f i = v := by simpa [fix] using a i
  refine ⟨f,fun j => ?_,b,e⟩
  by_cases z : j = i
  · simpa [z,e] using u
  simpa [fix,z] using a j

end Mettapedia.Combinatorics.WitnessRigidity.Rado
