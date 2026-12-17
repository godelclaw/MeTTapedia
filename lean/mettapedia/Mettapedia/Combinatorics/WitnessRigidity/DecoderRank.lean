import Mettapedia.Combinatorics.WitnessRigidity.DecoderWidth

/-!
# Hilbert function bounds for coded observations

Every polynomial observation of degree j in the decoded readings is
available at degree jd in a degree-d code. Counting distinct squarefree
monomials gives a bound for each j. At degree one, a private change in
each coordinate can already force the full width.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity.Observation

variable {X ι K : Type*} [Field K] [Fintype X] [Fintype ι] [DecidableEq ι]
  {V : Set (X → K)} {p : X → Finset ι} {d k : ℕ}

theorem bit_rank (K : Type*) [Field K] (p : X → Finset ι) (d : ℕ) :
    finrank K (power (bits K p) d) ≤ Fintype.card {S : Finset ι // S.card ≤ d} := by
  let m := fun (S : {S : Finset ι // S.card ≤ d}) x => monomial K S.val (p x)
  suffices power (bits K p) d ≤ Submodule.span K (Set.range m) from
    (Submodule.finrank_mono this).trans (finrank_range_le_card m)
  intro f hf
  obtain ⟨g,b,eq⟩ := power_bits.mp hf
  rw [funext eq]
  let U := Submodule.span K (Set.range m)
  have law : LinearLaw (fun f => f ∈ U) :=
    ⟨U.zero_mem,fun a b => U.add_mem a b,fun a {_} => U.smul_mem a⟩
  exact b.degree.test p law fun S hS => Submodule.subset_span ⟨⟨S,hS⟩,rfl⟩

theorem CanDecode.hilbert (h : CanDecode V d k) (j : ℕ) :
    finrank K (power V j) ≤ Fintype.card {S : Finset (Fin k) // S.card ≤ j*d} := by
  obtain ⟨q,hq⟩ := h
  exact (Submodule.finrank_mono (hq.power_le j)).trans (bit_rank K q _)

theorem affine_rank (K : Type*) [Field K] (p : X → Finset ι) :
    finrank K (power (bits K p) 1) ≤ Fintype.card ι + 1 := by
  let cols : Option ι → X → K
    | none => fun _ => 1
    | some i => fun x => bit K i (p x)
  have h : power (bits K p) 1 ≤ Submodule.span K (Set.range cols) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,hn,u,hu,rfl⟩
    apply Submodule.subset_span
    interval_cases n
    · exact ⟨none,by simp [cols]⟩
    · obtain ⟨i,e⟩ := hu 0
      exact ⟨some i,by simp [cols,← e]⟩
  exact (Submodule.finrank_mono h).trans
    ((finrank_range_le_card cols).trans Fintype.card_option.le)

theorem CanDecode.affine (h : CanDecode V 1 k) : finrank K (power V 1) ≤ k+1 := by
  obtain ⟨q,hq⟩ := h
  have b := hq.power_le 1
  rw [mul_one] at b
  simpa using (Submodule.finrank_mono b).trans (affine_rank K q)

omit [DecidableEq ι] in
/-- A pair of states detects one reading while fixing all other members
of the distinguished family. Additional readings are allowed. -/
theorem private_changes [Nonempty X] {u : ι → X → K} (mem : ∀ i, u i ∈ V)
    (change : ∀ i, ∃ x y, u i x ≠ u i y ∧ ∀ j, j ≠ i → u j x = u j y) :
    Fintype.card ι + 1 ≤ finrank K (power V 1) := by
  let cols : Option ι → X → K
    | none => fun _ => 1
    | some i => u i
  have lin : LinearIndependent K cols := by
    rw [Fintype.linearIndependent_iff]
    intro c eq
    have e (x : X) : c none + ∑ j, c (some j) * u j x = 0 := by
      simpa [sum_apply,Fintype.sum_option,cols] using congrFun eq x
    have all (i) : c (some i) = 0 := by
      obtain ⟨x,y,h,r⟩ := change i
      have z := sub_eq_zero.mpr ((e x).trans (e y).symm)
      rw [add_sub_add_left_eq_sub, ← sum_sub_distrib, sum_eq_single_of_mem i (mem_univ _),
        ← mul_sub] at z
      · exact (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr h)
      intro j _ ne
      rw [r j ne,sub_self]
    rintro (_|i)
    · simpa [all] using e (Classical.arbitrary X)
    · exact all i
  have sub : Submodule.span K (Set.range cols) ≤ power V 1 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨(_|i),rfl⟩
    · exact constant _
    · exact observe (mem i)
  simpa only [finrank_span_eq_card lin,Fintype.card_option] using Submodule.finrank_mono sub

theorem affine_optimal [Nonempty X] (K : Type*) [Field K] (inj : Function.Injective p)
    (edge : ∀ i, ∃ x y, i ∉ p x ∧ p y = insert i (p x)) :
    width (bits K p) 1 = ↑(Fintype.card ι) := by
  refine width_eq.mpr ⟨direct K inj, ?_⟩
  intro k hk
  have h : Fintype.card ι + 1 ≤ finrank K (power (bits K p) 1) := by
    apply private_changes (V := bits K p) (u := fun i x => bit K i (p x)) (fun i => ⟨i,rfl⟩)
    intro i
    obtain ⟨x,y,hx,hy⟩ := edge i
    exact ⟨x,y,by simp [bit,hx,hy],fun j ne => by simp [bit,hy,ne]⟩
  exact Nat.le_of_succ_le_succ (h.trans (CanDecode.affine hk))

end Mettapedia.Combinatorics.WitnessRigidity.Observation
