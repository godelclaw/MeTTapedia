import Mettapedia.Combinatorics.WitnessRigidity.CommitmentCycle

/-!
# Complete classification with two observers
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Commitment
open Finset JointTest TreeTransport UniformTransport ForestTransport RationalTransport
open scoped Classical
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
variable {p : X → ℝ} {q : Y → ℝ} {f : I → X ⊕ Y → X ⊕ Y}
def UniformPair (p : X → ℝ) (q : Y → ℝ) :=
  ∃ (s : Finset X) (t : Finset Y), s.Nonempty ∧ s.card = t.card ∧
    p = uniform s ∧ q = uniform t

theorem pair_gain (c : X → Y → ℝ) (d : Fin 2 → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ) :
    gain c d p q = excess c (d 0) (d 1) p q := by
  simp [gain,Fin.sum_univ_two,excess,sub_add_eq_sub_sub]

theorem two (hp : Law p) (hq : Law q) : Pinned (Fin 2) p q ↔ UniformPair p q := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := RationalTransport.single_out hp hq h
    obtain ⟨s,_,t,_,hs,he,hu⟩ :=
      uniform_witness hp hq 0 (tariffs g 0) (tariffs g 1)
    have ht := card_pos.mp (he ▸ card_pos.mpr hs : 0 < t.card)
    have hh := hg _ _ (uniform_law hs) (uniform_law ht)
    rw [pair_gain,pair_gain] at hh
    exact ⟨s,t,hs,he,(hh.mp hu).1.symm,(hh.mp hu).2.symm⟩
  rintro ⟨s,t,hs,he,rfl,rfl⟩
  exact uniform_pinned hs he

omit [Fintype X] [Fintype Y] in
theorem pure_card {s : Finset X} {t : Finset Y} (h : Pure (uniform s) (uniform t)) :
    s.card = 1 := by
  obtain ⟨x,_,hx,_⟩ := h
  have hh : s = {x} := by
    ext z
    rw [← uniform_pos,hx]
    by_cases hz : z = x <;> simp [point,hz]
  simp [hh]

theorem essential_two (hp : Law p) (hq : Law q) :
    Essential (Fin 2) p q ↔
      ∃ (s : Finset X) (t : Finset Y), 2 ≤ s.card ∧ s.card = t.card ∧
        p = uniform s ∧ q = uniform t := by
  rw [Essential,two hp hq]
  constructor
  · rintro ⟨⟨s,t,hs,he,rfl,rfl⟩,hn⟩
    refine ⟨s,t,?_,he,rfl,rfl⟩
    by_contra! h
    have hh : s.card = 1 := by have := card_pos.mpr hs; omega
    obtain ⟨x,rfl⟩ := card_eq_one.mp hh
    obtain ⟨y,rfl⟩ := card_eq_one.mp (he.symm.trans hh)
    exact hn ⟨x,y,by funext z; simp [uniform,point,mark],by funext z; simp [uniform,point,mark]⟩
  rintro ⟨s,t,hs,he,rfl,rfl⟩
  exact ⟨⟨s,t,card_pos.mp (by omega),he,rfl,rfl⟩,fun h => by have := pure_card h; omega⟩

end Mettapedia.Combinatorics.WitnessRigidity.Commitment
