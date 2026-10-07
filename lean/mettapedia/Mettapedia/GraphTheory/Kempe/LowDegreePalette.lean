import Mettapedia.GraphTheory.Kempe.PairDecomposition
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Low-degree Kempe lifting for any finite palette

This is the relative low-degree argument of Las Vergnas and Meyniel
(1981), as recalled in Lemma 1.1 of *Kempe changes in degenerate graphs*,
https://arxiv.org/abs/2112.02313. The exterior is arbitrary.

A vertex with fewer neighbours than colours can be restored throughout
an exterior Kempe history. The preliminary colour is selected by a
cardinality argument; no enumeration of colourings is needed. Proper
partial transpositions are decomposed into actual component switches.
-/

namespace SimpleGraph.Coloring

variable {V α : Type*} [DecidableEq V] [Fintype α] [DecidableEq α]

/-- A partial transposition on fewer neighbours than colours admits a
compatible preliminary and final colour at the restored vertex. -/
theorem bridge_colours_of_card (S : Finset V) (old next : V → α) (a b c : α)
    (hcard : S.card < Fintype.card α) (hc : ∀ x ∈ S, c ≠ old x)
    (hpair : ∀ x ∈ S, next x = old x ∨ next x = Equiv.swap a b (old x)) :
    ∃ z z' : α, (∀ x ∈ S, z ≠ old x) ∧ (∀ x ∈ S, z' ≠ next x) ∧
      (z' = z ∨ z' = Equiv.swap a b z) := by
  classical
  by_cases hab : a = b
  · subst b
    refine ⟨c, c, hc, ?_, Or.inl rfl⟩
    intro x hx
    have he : next x = old x := by simpa using hpair x hx
    simpa only [he] using hc x hx
  by_cases free : ∃ z : α, z ≠ a ∧ z ≠ b ∧ ∀ x ∈ S, z ≠ old x
  · obtain ⟨z, hza, hzb, hz⟩ := free
    refine ⟨z, z, hz, ?_, Or.inl rfl⟩
    intro x hx
    rcases hpair x hx with he | he
    · simpa only [he] using hz x hx
    · rw [he]
      intro eq
      have := congrArg (Equiv.swap a b) eq
      exact hz x hx (by simpa [Equiv.swap_apply_of_ne_of_ne hza hzb] using this)
  have covered : ∀ z : α, z ≠ a → z ≠ b → ∃ x ∈ S, old x = z := by
    intro z hza hzb
    by_contra! hn
    exact free ⟨z, hza, hzb, fun x hx => (hn x hx).symm⟩
  let paired := S.filter (fun x => old x = a ∨ old x = b)
  let outside := S.filter (fun x => ¬(old x = a ∨ old x = b))
  have cover : (Finset.univ.erase a).erase b ⊆ outside.image old := by
    intro z hz
    have hza : z ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    have hzb : z ≠ b := (Finset.mem_erase.mp hz).1
    obtain ⟨x, hx, he⟩ := covered z hza hzb
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
      ⟨hx, by simpa [he] using And.intro hza hzb⟩, he⟩
  have outside_card : Fintype.card α - 2 ≤ outside.card := by
    have bound := (Finset.card_le_card cover).trans (Finset.card_image_le)
    have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ _⟩
    simpa [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
      Nat.sub_sub] using bound
  have split : paired.card + outside.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (fun x => old x = a ∨ old x = b)
  have paired_card : paired.card ≤ 1 := by omega
  have cp : c = a ∨ c = b := by
    by_contra! h
    obtain ⟨x, hx, he⟩ := covered c h.1 h.2
    exact hc x hx he.symm
  have fixed (x : V) (hx : x ∈ S) (hout : x ∉ paired) : next x = old x := by
    have hp : old x ≠ a ∧ old x ≠ b := by
      simpa [paired, hx] using hout
    rcases hpair x hx with h | h
    · exact h
    · simpa [Equiv.swap_apply_of_ne_of_ne hp.1 hp.2] using h
  by_cases nonempty : paired.Nonempty
  · obtain ⟨u, hu⟩ := nonempty
    have huS := (Finset.mem_filter.mp hu).1
    have unique (x : V) (hx : x ∈ paired) : x = u :=
      Finset.card_le_one.mp paired_card x hx u hu
    by_cases same : next u = old u
    · refine ⟨c, c, hc, ?_, Or.inl rfl⟩
      intro x hx
      by_cases hp : x ∈ paired
      · simpa [unique x hp, same] using hc u huS
      · simpa [fixed x hx hp] using hc x hx
    · have swapped : next u = Equiv.swap a b (old u) := (hpair u huS).resolve_left same
      refine ⟨c, Equiv.swap a b c, hc, ?_, Or.inr rfl⟩
      intro x hx
      by_cases hp : x ∈ paired
      · rw [unique x hp, swapped]
        exact (Equiv.swap a b).injective.ne (hc u huS)
      · rw [fixed x hx hp]
        have out : old x ≠ a ∧ old x ≠ b := by simpa [paired, hx] using hp
        rcases cp with rfl | rfl
        · simpa only [Equiv.swap_apply_left] using Ne.symm out.2
        · simpa only [Equiv.swap_apply_right] using Ne.symm out.1
  · refine ⟨c, c, hc, ?_, Or.inl rfl⟩
    intro x hx
    simpa [fixed x hx (fun hp => nonempty ⟨x, hp⟩)] using hc x hx

variable [Fintype V] {G H : SimpleGraph V} [DecidableRel G.Adj]

/-- Restoring a vertex of degree below the palette size preserves a
proper partial transposition on all other vertices. -/
theorem partial_swap_lifts_vertex_palette (v : V) (hdeg : G.degree v < Fintype.card α)
    (haway : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → H.Adj x y)
    (old : G.Coloring α) (next : H.Coloring α) (a b : α)
    (hpair : ∀ x, x ≠ v → next x = old x ∨ next x = Equiv.swap a b (old x)) :
    ∃ final : G.Coloring α, final ∈ G.KempeClosure old ∧
      ∀ x, x ≠ v → final x = next x := by
  classical
  obtain ⟨z, z', hz, hz', hzz'⟩ := bridge_colours_of_card (G.neighborFinset v)
    old next a b (old v) hdeg
    (fun x hx => old.valid ((G.mem_neighborFinset v _).mp hx))
    (fun x hx => hpair x ((G.mem_neighborFinset v _).mp hx).ne.symm)
  have hz (x : V) (hx : G.Adj v x) := hz x ((G.mem_neighborFinset v _).mpr hx)
  have hz' (x : V) (hx : G.Adj v x) := hz' x ((G.mem_neighborFinset v _).mpr hx)
  let prepared : G.Coloring α := .mk (fun x => if x = v then z else old x) (by
    intro x y hxy
    by_cases hx : x = v <;> by_cases hy : y = v
    · exact (hxy.ne (hx.trans hy.symm)).elim
    · simpa [hx, hy] using hz y (hx ▸ hxy)
    · simpa [hx, hy] using (hz x (hy ▸ hxy.symm)).symm
    · simpa [hx, hy] using old.valid hxy)
  let final : G.Coloring α := .mk (fun x => if x = v then z' else next x) (by
    intro x y hxy
    by_cases hx : x = v <;> by_cases hy : y = v
    · exact (hxy.ne (hx.trans hy.symm)).elim
    · simpa [hx, hy] using hz' y (hx ▸ hxy)
    · simpa [hx, hy] using (hz' x (hy ▸ hxy.symm)).symm
    · simpa [hx, hy] using next.valid (haway x y hx hy hxy))
  have prepared_apply (x : V) : prepared x = (if x = v then z else old x) := rfl
  have final_apply (x : V) : final x = (if x = v then z' else next x) := rfl
  have hprep : prepared ∈ G.KempeClosure old := by
    apply old.mem_kempeClosure_of_pointwise_swap prepared (old v) z
    intro x
    by_cases hx : x = v
    · right; simp [prepared_apply, hx]
    · left; simp [prepared_apply, hx]
  have hfinal : final ∈ G.KempeClosure prepared := by
    apply prepared.mem_kempeClosure_of_pointwise_swap final a b
    intro x
    by_cases hx : x = v
    · simpa [prepared_apply, final_apply, hx] using hzz'
    · simpa [prepared_apply, final_apply, hx] using hpair x hx
  exact ⟨final, hprep.trans hfinal, fun x hx => by simp [final_apply, hx]⟩

/-- Every smaller history lifts, allowing preliminary local recolourings
and several physical switches for each smaller step. -/
theorem kempeClosure_lifts_vertex_palette (v : V) (hdeg : G.degree v < Fintype.card α)
    (haway : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → H.Adj x y)
    {C D : H.Coloring α} (history : D ∈ H.KempeClosure C)
    (old : G.Coloring α) (hold : ∀ x, x ≠ v → old x = C x) :
    ∃ final : G.Coloring α, final ∈ G.KempeClosure old ∧
      ∀ x, x ≠ v → final x = D x := by
  induction history with
  | refl => exact ⟨old, .refl, hold⟩
  | @tail D next hpath step ih =>
    obtain ⟨middle, hmiddle, hagree⟩ := ih
    obtain ⟨a, b, K, rfl⟩ := step
    obtain ⟨final, hfinal, hlast⟩ := partial_swap_lifts_vertex_palette v hdeg haway middle
      (D.swapOnKempeComponent a b K) a b (fun x hx => by
        rw [hagree x hx]
        by_cases hK : x ∈ D.kempeComponentSet a b K
        · exact Or.inr (D.swapOnKempeComponent_apply_of_mem hK)
        · exact Or.inl (D.swapOnKempeComponent_apply_of_not_mem hK))
    exact ⟨final, hmiddle.trans hfinal, hlast⟩

end SimpleGraph.Coloring
