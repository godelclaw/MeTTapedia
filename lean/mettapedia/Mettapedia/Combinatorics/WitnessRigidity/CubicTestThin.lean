import Mettapedia.Combinatorics.WitnessRigidity.CubicTestSplit

/-!
# Two overlapping contractions exclude five terms in a single plane
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubicTest
open Finset
open scoped Classical

variable {I : Type*} {a b c d : Probe I} {s t u : Finset I}
variable {w f g : I → ℚ} {L : List (Probe I)} {i j k : I}

theorem exclude_five (p : Costs s [a,b,c,d]) (eight : s.card = 8)
    (sub : t ⊆ s) (five : t.card = 5) : ¬Flat a t := by
  intro flat
  have split := exclude_flat p eight.le
  obtain ⟨j,hj,out,diff⟩ := outside flat split (card_pos.mp (by omega))
  have cap (u) (inc : u ⊆ s) (kill : Kill a u) : u.card ≤ 2+1 := by
    have le := p.bound inc kill three
    omega
  obtain ⟨l⟩ := levels flat (by omega) le_rfl (flat.freq sub split cap)
  let rest (x : ℚ) := s \ insert j (fiber a t x)
  have cut (x : ℚ) (count : (fiber a t x).card = 2) :
      (rest x).card = 5 ∧ Flat b (rest x) := by
    have inc := insert_subset hj ((fiber_sub a t x).trans sub)
    have eq : (rest x).card = 5 := by
      unfold rest
      rw [card_sdiff_of_subset inc,card_insert_of_notMem
        (fun m => out (fiber_sub _ _ _ m)),count,eight]
    exact ⟨eq,plane (p.drop (Kill.out flat diff x)) eq⟩
  obtain ⟨sx,hx⟩ := cut _ l.fx
  obtain ⟨sy,hy⟩ := cut _ l.fy
  obtain ⟨i,ix,iy⟩ := overlap (show rest l.x ⊆ s from sdiff_subset)
    (show rest l.y ⊆ s from sdiff_subset) (by omega)
  have cover : s.erase j ⊆ rest l.x ∪ rest l.y := by
    intro k hk
    obtain ⟨ne,m⟩ := mem_erase.mp hk
    simp only [rest,mem_union,mem_sdiff,mem_insert,ne,false_or,m,true_and]
    by_cases inx : k ∈ fiber a t l.x
    · exact .inr fun iny => l.xy ((mem_filter.mp inx).2.symm.trans (mem_filter.mp iny).2)
    exact .inl inx
  have le := p.swap.max_flat (d := 2) three eight.le (erase_subset _ _)
    ((hx.join hy ix iy).inc cover) (exclude_flat p.swap eight.le)
  rw [card_erase_of_mem hj] at le
  omega

theorem thin (p : Costs s [a,b,c,d]) (eight : s.card = 8)
    (sub : t ⊆ s) (flat : Flat a t) : t.card ≤ 3 := by
  refine flat.size (d := 1) (flat.freq sub (exclude_flat p eight.le) ?_)
  intro u inc kill
  have le := p.bound inc kill three
  by_contra! h
  have eq : (s \ u).card = 5 := by rw [card_sdiff_of_subset inc]; omega
  exact exclude_five p.swap eight sdiff_subset eq (plane (p.drop kill) eq)

end Mettapedia.Combinatorics.WitnessRigidity.CubicTest
