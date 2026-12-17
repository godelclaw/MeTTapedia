import FullConstant

/-!
# Seven sites from just two small-layer tests

The two tests can be restricted to six-site sets with fewer than
sixteen full words. Neither an exact census at equality nor a
constant-word premise occurs in this implication.
-/

namespace SignedFaces.Six

open Finset Incidence

def GapBelow : Prop :=
  ∀ c S, allowed c → Span (n := 6) S c → S.card = 23 → (layer S 6).card ≤ 15 →
    ∀ z ∈ S, wt z ≠ 4 ∧ wt z ≠ 5

def CountsBelow : Prop :=
  ∀ c S, allowed c → Span (n := 6) S c → S.card = 23 → (layer S 6).card ≤ 12 →
    (layer S 6).card ≤ 8 ∧ (layer S 3).card ≤ 8

theorem layer_cube (S : Row) : layer S 6 = cube S := filter_congr fun z _ => wt_full z

theorem from_small (gap : GapBelow) (counts : CountsBelow) : SizeBounds := by
  intro c S hc hs
  refine ⟨Cube.floor c S hc hs,fun l => ?_⟩
  obtain ⟨a,ha⟩ := hs
  have g : Min S a c := ⟨l,hc,ha⟩
  have cap : (layer S 6).card ≤ 16 := by rw [layer_cube]; exact g.cap
  refine ⟨?_,cap,counts c S hc ⟨a,ha⟩ l⟩
  by_cases n : (layer S 6).card ≤ 15
  · exact gap c S hc ⟨a,ha⟩ l n
  have m : Many S a c := ⟨g,by rw [← layer_cube]; omega⟩
  intro z hz
  by_cases f : Full z
  · have := (wt_full _).mpr f; omega
  have := m.width (mem_filter.mpr ⟨hz,f⟩)
  omega

theorem seven_of_small (gap : GapBelow) (counts : CountsBelow)
    {c : ℚ} {S : Finset Word} (hc : allowed c) (hs : Span S c) : 36 ≤ S.card := by
  apply le_trans _ (card_image_le (s := S) (f := Incidence.flip))
  apply seven_saturated
  apply sizes_imply (from_small gap counts) hc hs
  intro i e le
  have z : Equiv.swap (0 : Letter) 1 1 = 0 := by simp
  rw [← z,projected_count i 1 6 le,projected_count i 1 0 le]
  intro f
  change (layer (drop S i 1) 6).card = 16 at f
  rw [layer_cube] at f
  have sp := contraction hs i 1
  rw [show -slope 1 * c = 0 by norm_num [slope]] at sp
  obtain ⟨b,hb⟩ := sp
  have g : Many (drop S i 1) b 0 := ⟨⟨e,by unfold allowed; decide,hb⟩,f⟩
  exact card_pos.mpr ⟨_,mem_filter.mpr ⟨g.constant,by simp [wt]⟩⟩

/-- Composition with the two usual unrestricted six-site statements. -/
theorem seven_of_widths
    (gap : ∀ c S, allowed c → Span (n := 6) S c → S.card = 23 →
      ∀ z ∈ S, wt z ≠ 4 ∧ wt z ≠ 5)
    (counts : ∀ c S, allowed c → Span (n := 6) S c → S.card = 23 →
      ((layer S 6).card = 8 ∧ (layer S 3).card = 8) ∨
      ((layer S 6).card = 16 ∧ (layer S 3).card = 0))
    {c : ℚ} {S : Finset Word} (hc : allowed c) (hs : Span S c) : 36 ≤ S.card := by
  apply seven_of_small (fun c S l e t _ => gap c S l e t) _ hc hs
  intro c S l e t p
  have := counts c S l e t
  omega

#print axioms seven_of_widths

end SignedFaces.Six
