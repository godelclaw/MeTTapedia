import Mettapedia.Combinatorics.WitnessRigidity.SwitchCutCapacity

/-!
# When the capacity bound is sharp

In a loopless network it suffices to attain the capacity at singleton
cuts. For a proposed global state, complete the incident data at each
site separately, then keep just that site's local symbol. The symbols
agree at all links and yield one global realization.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchCut
open Matrix Finset
open scoped Classical

namespace Network

variable {I H E V K : Type*} [Fintype I] [DecidableEq I] [Fintype H]
  [Fintype E] {G : Network I H E V} {W : H → Finset V}

omit [Fintype I] [DecidableEq I] [Fintype E] [Fintype H] in
theorem glue (loopless : ∀ h, G.src h ≠ G.dst h)
    (g : H → V) (w : I → I → E)
    (ok : ∀ i, G.valid (w i))
    (localState : ∀ i h, G.crosses {i} h → G.send h (w i (G.src h)) = g h) :
    G.valid (fun i => w i i) ∧ ∀ h, G.send h (w (G.src h) (G.src h)) = g h := by
  have a (h : H) := localState (G.src h) h (by simp [crosses, (loopless h).symm])
  have b (h : H) := localState (G.dst h) h (by simp [crosses, loopless h])
  exact ⟨⟨fun i => (ok i).1 i, fun h =>
    (a h).trans ((b h).symm.trans ((ok (G.dst h)).2 h))⟩,a⟩

theorem Within.full_of_singletons (bound : G.Within W)
    (loopless : ∀ h, G.src h ≠ G.dst h)
    (sat : ∀ i, G.count {i} = G.capacity W {i}) : G.Full W := by
  classical
  intro g hg
  have lift (i : I) : ∃ p, G.valid p ∧
      ∀ h, G.crosses {i} h → G.send h (p (G.src h)) = g h := by
    let t (h : H) := if G.crosses {i} h then some (g h) else none
    have mem : t ∈ Fintype.piFinset (G.options W {i}) := by
      apply Fintype.mem_piFinset.mpr
      intro h
      by_cases e : G.crosses {i} h <;> simp [t,options,e,hg h]
    have sub := bound.subset {i}
    have eq := eq_of_subset_of_card_le sub (by rw [options_card]; exact (sat i).ge)
    rw [← eq, mem_traces] at mem
    obtain ⟨p,hp,e⟩ := mem
    refine ⟨p,hp,fun h hc => ?_⟩
    simpa [t,trace,hc] using congrFun e h
  choose w hw loc using lift
  exact ⟨_,glue loopless g w hw loc⟩

theorem Within.saturation (bound : G.Within W) (loopless : ∀ h, G.src h ≠ G.dst h)
    (pos : ∀ h, (W h).Nonempty) :
    G.Full W ↔ ∀ i, G.count {i} = G.capacity W {i} :=
  ⟨fun full i => full.count_eq bound pos {i}, bound.full_of_singletons loopless⟩

theorem Within.maximal (bound : G.Within W) (loopless : ∀ h, G.src h ≠ G.dst h)
    (pos : ∀ h, (W h).Nonempty) (K : Type*) [Field K] :
    (evaluate (indicator K G.valid) (grid K) (grid K)).rank = ∑ s, G.capacity W s ↔
      G.Full W := by
  rw [G.exact, sum_eq_sum_iff_of_le (fun s _ => bound.le s)]
  exact ⟨fun h => bound.full_of_singletons loopless (fun i => h _ (mem_univ {i})),
    fun h s _ => h.count_eq bound pos s⟩

theorem Within.forced {A B : Type*} [Fintype B] [Field K] (bound : G.Within W)
    (loopless : ∀ h, G.src h ≠ G.dst h) (pos : ∀ h, (W h).Nonempty)
    {x : A → I → E → K} {y : B → I → E → K}
    (sharp : (evaluate (indicator K G.valid) x y).rank = ∑ s, G.capacity W s) :
    G.Full W := by
  apply (bound.maximal loopless pos K).mp
  rw [G.exact]
  exact le_antisymm (sum_le_sum (fun s _ => bound.le s)) (sharp.ge.trans (G.rank_le x y))

end Network

end Mettapedia.Combinatorics.WitnessRigidity.SwitchCut
