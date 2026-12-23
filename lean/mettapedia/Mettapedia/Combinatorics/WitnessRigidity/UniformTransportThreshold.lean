import Mettapedia.Combinatorics.WitnessRigidity.UniformTransportFull

/-!
# When near-maximal loss forces exact maximal loss on a subset
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
open Finset JointTest TreeTransport
open scoped Classical


variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {d e : X → Y → ℝ}

theorem penalty_threshold (hp : Law p) (hq : Law q)
    (hu : UnitPrice d) (hv : UnitPrice e) (hd : Integral d) (he : Integral e)
    {m : ℕ} (hm : min (live p).card (live q).card ≤ m)
    (h : (m : ℝ) * (1 - penalty d e p q) < 1) :
    ∃ s ⊆ live p, ∃ t ⊆ live q, s.Nonempty ∧ s.card = t.card ∧ s.card ≤ m ∧
      penalty d e (uniform s) (uniform t) = 1 := by
  obtain ⟨s,hs,t,ht,h₁,h₂,hn,hh⟩ :=
    threshold hp hq (hd.add he) hd he hm (k := 1) (by simpa [penalty] using h)
  have ht' : t.Nonempty := card_pos.mp (h₂ ▸ card_pos.mpr h₁)
  exact ⟨s,hs,t,ht,h₁,h₂,hn,le_antisymm (ceiling (uniform_law h₁) (uniform_law ht') hu hv)
    (by simpa [penalty] using hh)⟩

omit [Fintype X] in
theorem uniform_pos {s : Finset X} {x : X} : 0 < uniform s x ↔ x ∈ s := by
  by_cases hx : x ∈ s
  · have hn : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr (show s.Nonempty from ⟨x,hx⟩)
    simp [uniform,mark,hx,hn]
  simp [uniform,mark,hx]

theorem live_uniform (s : Finset X) : live (uniform s) = s := by
  ext
  simp [live,uniform_pos]

theorem worst_case (c d e : X → Y → ℝ) [Nonempty X] [Nonempty Y] :
    ∃ (s : Finset X) (t : Finset Y), s.Nonempty ∧ s.card = t.card ∧
      ∀ p q, Law p → Law q → excess c d e p q ≤ excess c d e (uniform s) (uniform t) := by
  let S := univ.filter (fun z : Finset X × Finset Y => z.1.Nonempty ∧ z.1.card = z.2.card)
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨⟨s,t⟩,hs,hm⟩ := exists_max_image S
    (fun z => excess c d e (uniform z.1) (uniform z.2))
    ⟨({x},{y}),by simp [S]⟩
  refine ⟨s,t,(mem_filter.mp hs).2.1,(mem_filter.mp hs).2.2,?_⟩
  intro p q hp hq
  obtain ⟨u,_,v,_,hu,hc,he⟩ := uniform_witness hp hq c d e
  exact he.trans (hm (u,v) (mem_filter.mpr ⟨mem_univ _,hu,hc⟩))


end Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
