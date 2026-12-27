import Mettapedia.Combinatorics.WitnessRigidity.FixedWitnessPartial

/-!
# A simultaneous test for any finite list of strict thresholds
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
open Finset Priced
open scoped Classical

variable {W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w v : W} {s d t : Finset W} {u : W → ℝ} {x : X} {ε : ℝ}

variable {I : Type*} {δ : ℝ}

theorem Intersection.weaken (h : Intersection R p w d ε) (le : ε ≤ δ) :
    Intersection R p w d δ := by
  intro b separate
  refine h b (fun v hv => ?_)
  obtain ⟨z,hz,t⟩ := separate v hv
  exact ⟨z,hz,fun r => lt_of_le_of_lt (by gcongr) (t r)⟩

/-- An index can disappear, repeat a rival, or impose a stronger cut. -/
theorem Intersection.list (h : Intersection R p w d ε) (live : ∃ x, R w x)
    (s : Finset I) (f : I → W) (mem : ∀ i ∈ s, f i ∈ d) (b : I → ℝ)
    (separate : ∀ i ∈ s, ∃ z, R w z ∧ (R (f i) z → b i + ε < gap p w (f i) z)) :
    ∃ x, R w x ∧ ∀ i ∈ s, R (f i) x → b i < gap p w (f i) x := by
  have one (v : W) : ∃ t : ℝ, (∀ i ∈ s, f i = v → b i ≤ t) ∧
      ∃ z, R w z ∧ (R v z → t + ε < gap p w v z) := by
    let a := s.filter (fun i => f i = v)
    by_cases ne : a.Nonempty
    · obtain ⟨i,hi,maximal⟩ := exists_max_image a b ne
      obtain ⟨hs,e⟩ := mem_filter.mp hi
      refine ⟨b i,fun j hj he => maximal j (mem_filter.mpr ⟨hj,he⟩),?_⟩
      rw [← e]
      exact separate i hs
    obtain ⟨z,hz⟩ := live
    refine ⟨gap p w v z - ε - 1,fun i hi e => ?_,z,hz,fun _ => by linarith⟩
    exact (ne ⟨i,mem_filter.mpr ⟨hi,e⟩⟩).elim
  choose t high bad using one
  obtain ⟨x,hx,all⟩ := h t (fun v _ => bad v)
  exact ⟨x,hx,fun i hi r => lt_of_le_of_lt (high _ i hi rfl) (all _ (mem i hi) r)⟩

theorem Intersection.mono (h : Intersection R p w d ε) (live : ∃ x, R w x)
    (sub : s ⊆ d) : Intersection R p w s ε :=
  fun b => h.list live s id (fun _ hv => sub hv) b

theorem Intersection.insert [DecidableEq W] (h : Intersection R p w d ε) (nn : 0 ≤ ε) :
    Intersection R p w (insert w d) ε := by
  intro b separate
  obtain ⟨x,hx,t⟩ := h b (fun v hv => separate v (mem_insert_of_mem hv))
  refine ⟨x,hx,fun v hv r => ?_⟩
  rcases mem_insert.mp hv with e | e
  · subst v
    obtain ⟨z,hz,l⟩ := separate w (mem_insert_self ..)
    have le := l hz
    simp [gap] at le ⊢
    linarith
  exact t v e r

theorem Intersection.nonneg (h : Intersection R p w d ε) (live : ∃ x, R w x)
    (hw : w ∈ d) : 0 ≤ ε := by
  by_contra! neg
  obtain ⟨z,hz⟩ := live
  obtain ⟨x,hx,t⟩ := h.list ⟨z,hz⟩ {w} id (by simpa using hw) (fun _ => 0) (by
    simp only [mem_singleton,forall_eq,id_eq]
    exact ⟨z,hz,fun _ => by simpa [gap] using neg⟩)
  have no := t w (mem_singleton_self w) hx
  simp [gap] at no

end Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
