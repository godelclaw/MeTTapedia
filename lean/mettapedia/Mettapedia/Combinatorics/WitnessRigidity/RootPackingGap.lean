import Mettapedia.Combinatorics.WitnessRigidity.RootPackingSurvive

/-!
# The loss from asking for a single set of witnesses can be arbitrarily large
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RootPacking
open Finset
open scoped Classical

variable {X I : Type*}

noncomputable section

open Twin
variable {m : ℕ} {J : Finset (Option Bool)} {D : Finset (Site m)} {b : Bool}

theorem Twin.omit_leaf (c : Bool) (i : Fin m) :
    (Sum.inr (Sum.inr (c,i)) : Site m) ∉ core Sum.inl arc twins := by
  let D : Finset (Site m) := {Sum.inr (Sum.inl c)}
  have hd : Fault Sum.inl twins D := ⟨by simp [D,count],by simp [D]⟩
  intro hx
  obtain ⟨j,hj,S,hs,hy,ho,hr⟩ :=
    (pool_mem.mp (core_mem.mp hx D hd)).resolve_left (by simp [D])
  obtain ⟨z,hz,hzy⟩ := hs.incoming hy (by simp)
  rcases z with (k|d|y)
  · have hh := hr k hz
    subst k
    cases j with
    | none => simp [twins] at hj
    | some _ => exact hzy
  · have he : d = c := hzy
    exact disjoint_left.mp ho (by simp [D,he]) hz
  · exact hzy

theorem Twin.fixed (m : ℕ) :
    (core Sum.inl (arc (m := m)) twins).card = 4 := by
  let S : Finset (Site m) := twins.disjSum (univ.disjSum ∅)
  have he : core Sum.inl (arc (m := m)) twins = S := by
    ext x
    constructor
    · intro hx
      rcases x with (i|b|⟨c,j⟩)
      · have hd : Fault Sum.inl twins (∅ : Finset (Site m)) :=
          ⟨by simp [count],by simp⟩
        have h₀ := ((pool_mem.mp (core_mem.mp hx _ hd)).resolve_left (by simp)).terminal
        simpa [S] using h₀
      · simp [S]
      · exact False.elim (omit_leaf c j hx)
    · intro hx
      refine core_mem.mpr (fun D hd => ?_)
      rcases x with (i|b|y)
      · exact pool_mem.mpr (.inr (Draw.start Sum.inl_injective arc hd (by simpa [S] using hx)))
      · exact gateway hd (b := true) (by simp [twins]) b
      · simp [S] at hx
  rw [he]
  simp [S,count]

theorem Twin.gap (m : ℕ) :
    Supply Sum.inl (arc (m := m)) (sizes m) ∧
    (∑ i ∈ twins, sizes m i) = (core Sum.inl (arc (m := m)) twins).card + m ∧
    ∃ P, Pack (paths Sum.inl_injective (arc (m := m))) (sizes m) P ∧
      univ.biUnion P = univ := by
  refine ⟨supply m,?_,?_⟩
  · rw [sum_sizes,combined,count,fixed]
    omega
  · obtain ⟨P,p,h⟩ := (supply m).partition Sum.inl_injective (fun _ => Nat.succ_pos _) (fits m)
    refine ⟨P,p,?_⟩
    ext x
    have hh := congrArg (fun S => x ∈ S) h
    simpa [mem_biUnion] using hh

theorem Twin.strict (hm : 0 < m) : ¬ FixedSupply Sum.inl (arc (m := m)) (sizes m) := by
  intro h
  have he := h twins (card_pos.mp (by rw [count];decide))
  rw [(gap m).2.1] at he
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.RootPacking
