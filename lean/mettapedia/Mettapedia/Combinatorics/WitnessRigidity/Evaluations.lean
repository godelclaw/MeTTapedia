import Mettapedia.Combinatorics.WitnessRigidity.RankOne

/-!
# Two evaluations suffice at the ternary endpoint

An excess of exactly half the minimum can support two independent
centered forms. Prescribing two zeros in one cell leaves room for at
most one direction. Any surviving direction needs a double. Conversely
on a double a single prescribed zero forces the other one for free.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Y y x z : Finset ι}
variable {f g h : Finset ι → F} {D : Finset (Finset ι)}

theorem Pivot.restrict_pair (p : Pivot f Y) (t : 2 * weight f ≤ 3 * 2^Y.card)
    (hy : y ⊆ Y) (hx : x ∈ cell f Y y) (hz : z ∈ cell f Y y) (ne : x ≠ z) :
    RestrictedPivot f Y {x,z} := by
  refine ⟨p,?_⟩
  have bound (u) (hu : u ∈ Y.powerset) :
      allowance f Y {x,z} u + 1 ≤ (cell f Y u).card := by
    have := card_pos.mpr (p.nonempty (mem_powerset.mp hu))
    unfold allowance
    omega
  have sub : ({x,z} : Finset (Finset ι)) ⊆ cell f Y y :=
    insert_subset hx (singleton_subset_iff.mpr hz)
  have lt : allowance f Y {x,z} y + 1 < (cell f Y y).card := by
    have := card_le_card sub
    rw [card_pair ne] at this
    rw [allowance,card_sdiff_of_subset sub,card_pair ne]
    omega
  have hc := sum_lt_sum bound ⟨y,mem_powerset.mpr hy,lt⟩
  rw [sum_add_distrib, sum_cell_card, sum_const_nat (m := 1) (fun _ _ => rfl),
    card_powerset] at hc
  omega

theorem RestrictedPivot.needs_double (p : RestrictedPivot f Y D)
    (hg : Centered f Y g) (zg : ZeroOn D g) (lg : Live f g) :
    ∃ y ⊆ Y, (cell f Y y).card = 2 := by
  have ha := p.self_live zg hg lg
  obtain ⟨y,hy,hc,_⟩ := p.common_double zg zg hg hg hg hg ha ha
  exact ⟨y,hy,hc⟩

theorem RestrictedPivot.one_more (p : RestrictedPivot f Y D) :
    ∃ z, f z ≠ 0 ∧ ∀ g, Centered f Y g → ZeroOn D g → g z = 0 → ¬ Live f g := by
  by_cases hn : ∃ h, Centered f Y h ∧ ZeroOn D h ∧ Live f h
  · obtain ⟨h,hh,zh,lh⟩ := hn
    obtain ⟨z,hz,hne⟩ := (show Live f h from lh)
    refine ⟨z,hz,?_⟩
    intro g hg zg gz lg
    apply hne
    rcases p.rank_one zh zg hh hg lh lg with e|e <;> simp [e z hz,gz]
  obtain ⟨z,hz⟩ := p.nonempty (empty_subset _)
  exact ⟨z,(mem_cell.mp hz).1,fun g hg zg _ lg => hn ⟨g,hg,zg,lg⟩⟩

/-- Some two points on the support determine the restriction of every
centered form. The points can coincide when one evaluation suffices. -/
theorem Pivot.two_evaluations (p : Pivot f Y) (t : 2 * weight f ≤ 3 * 2^Y.card) :
    ∃ x z, f x ≠ 0 ∧ f z ≠ 0 ∧
      ∀ g, Centered f Y g → g x = 0 → g z = 0 → ¬ Live f g := by
  by_cases hd : ∃ y ⊆ Y, (cell f Y y).card = 2
  · obtain ⟨y,hy,hc⟩ := hd
    obtain ⟨x,b,ne,e⟩ := card_eq_two.mp hc
    have hx : x ∈ cell f Y y := by simp [e]
    have hb : b ∈ cell f Y y := by simp [e]
    obtain ⟨z,hz,kill⟩ := (p.restrict_pair t hy hx hb ne).one_more
    refine ⟨x,z,(mem_cell.mp hx).1,hz,?_⟩
    intro g hg gx gz
    exact kill g hg (by simp [ZeroOn,hg.double p hy e ne,gx]) gz
  by_cases hm : ∃ y ⊆ Y, 1 < (cell f Y y).card
  · obtain ⟨y,hy,hc⟩ := hm
    obtain ⟨x,hx,z,hz,ne⟩ := one_lt_card.mp hc
    have q := p.restrict_pair t hy hx hz ne
    refine ⟨x,z,(mem_cell.mp hx).1,(mem_cell.mp hz).1,?_⟩
    intro g hg gx gz lg
    exact hd (q.needs_double hg (by simp [ZeroOn,gx,gz]) lg)
  obtain ⟨x,hx⟩ := p.nonempty (empty_subset _)
  refine ⟨x,x,(mem_cell.mp hx).1,(mem_cell.mp hx).1,?_⟩
  rintro g hg _ _ ⟨a,ha,ga⟩
  have hy : a ∩ Y ⊆ Y := inter_subset_right
  have hc : (cell f Y (a ∩ Y)).card ≤ 1 := le_of_not_gt fun h => hm ⟨_,hy,h⟩
  have hs : {a} ⊆ cell f Y (a ∩ Y) := singleton_subset_iff.mpr (mem_cell.mpr ⟨ha,rfl⟩)
  exact ga (hg.single hy (eq_of_subset_of_card_le hs (by simpa using hc)).symm)

end Mettapedia.Combinatorics.WitnessRigidity
