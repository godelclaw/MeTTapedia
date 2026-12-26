import MettapediaFourColor.LocalPortSeamCross

/-!
# Localizing every reverse change at crossings of size at most nine

If there is a distant reverse change, it is unique and the exact
number of adjacent reverse changes is the degree minus eight.
Otherwise the three terminal paths on each side leave at most
the degree minus six neighbours available.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Seam
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}
  {b c : W → F2} {i j : W}

open Bend
variable {x y k w s t : W} {a : Bool}

variable {n : ℕ} [NeZero n] {v : Fin n → W} {l m : Fin n}

variable {K : SimpleGraph W}

theorem unique_remote (h : Pivot H z false b c x) (t : Tight H z b c)
    (ring : Divides H z) (wheel : Wheel H x v) (disk : Divides K v) (keep : Around H K x)
    (cap : n ≤ 9) (far : Remote H b c x y) (far' : Remote H b c x w) : y = w := by
  obtain ⟨r,pins⟩ := ordered_pins h t ring wheel far far' cap
  have dx : b x ≠ c x := fun e => distinct false (h.bx.symm.trans (e.trans h.cx))
  exact Classical.byContradiction fun ne => crossing wheel disk keep dx far far' ne pins

def Localized (H : SimpleGraph W) (b c : W → F2) (x : W) (n : ℕ) :=
  ∃ A : Finset W, (∀ u, u ∈ A ↔ H.Adj x u ∧ b u ≠ c u) ∧
    ((6 + A.card ≤ n ∧ ∀ u, u ≠ x → b u ≠ c u → u ∈ A) ∨
    (n = 8 + A.card ∧ ∃ y, Remote H b c x y ∧
      ∀ u, u ≠ x → b u ≠ c u → u ∈ A ∨ u = y))

theorem localize (h : Pivot H z false b c x) (t : Tight H z b c)
    (ring : Divides H z) (wheel : Wheel H x v) (disk : Divides K v) (keep : Around H K x)
    (cap : n ≤ 9) : Localized H b c x n := by
  classical
  let A := (changes v b c).image v
  have count : A.card = (changes v b c).card := Finset.card_image_of_injective _ wheel.inj
  have mem (u) : u ∈ A ↔ H.Adj x u ∧ b u ≠ c u := by
    constructor
    · intro hu
      obtain ⟨i,m,rfl⟩ := Finset.mem_image.mp hu
      exact ⟨wheel.base i,(Finset.mem_filter.mp m).2⟩
    rintro ⟨e,ne⟩
    obtain ⟨i,rfl⟩ := wheel.cover u e
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩,rfl⟩
  refine ⟨A,mem,?_⟩
  by_cases remote : ∃ y, Remote H b c x y
  · obtain ⟨y,far⟩ := remote
    have size := (full h t ring wheel far cap).1
    refine .inr ⟨by rw [count]; exact size,y,far,fun u ne diff => ?_⟩
    by_cases edge : H.Adj x u
    · exact .inl ((mem u).mpr ⟨edge,diff⟩)
    exact .inr (unique_remote h t ring wheel disk keep cap ⟨ne,diff,edge⟩ far)
  refine .inl ⟨by rw [count]; exact h.bound ring wheel,fun u ne diff => ?_⟩
  exact (mem u).mpr ⟨Classical.byContradiction (fun e => remote ⟨u,ne,diff,e⟩),diff⟩


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Seam
