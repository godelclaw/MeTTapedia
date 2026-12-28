import MettapediaFourColor.LocalPortBatchSpokes

/-!
# How many openings remain available in a single exterior
-/
namespace FourColor.Augment.Local.Port.Dual.Persist
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Moment.Chamber.Layer.Batch
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {W : Type} {G : SimpleGraph W} {p q r : W → Ink} {d m : Ink} {x y : W} {N : Finset W}

def Saturated (N : Finset W) (p : W → Ink) := ∀ a, ∃ i ∈ N, p i = a

def Alone (N : Finset W) (p : W → Ink) (y : W) :=
  ∀ i ∈ N, i ≠ y → p i ≠ p y

def choices (N : Finset W) (p : W → Ink) := N.filter (Alone N p)

def count (N : Finset W) (p : W → Ink) (c : Ink) := (N.filter fun i => p i = c).card

theorem repeated (h : N.card = 5) (sat : Saturated N p) :
    ∃ b, count N p b = 2 ∧ ∀ i, i ≠ b → count N p i = 1 := by
  have all (i) : 0 < count N p i := by
    obtain ⟨j,f,a⟩ := sat i
    exact Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨f,a⟩⟩
  let c := count N p
  have cap : ∑ i, c i = 5 := by
    change (∑ i : Ink, (N.filter fun d => p d = i).card) = 5
    exact (Finset.sum_card_fiberwise_eq_card_filter _ _ _).trans (by
      simp only [Finset.mem_univ,Finset.filter_true]
      exact h)
  let d (i : Ink) := c i - 1
  have plus (i : Ink) : c i = d i + 1 := (Nat.sub_add_cancel (all i)).symm
  have one : ∑ i, d i = 1 := by
    simp_rw [plus] at cap
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      show Fintype.card Ink = 4 by decide] at cap
    change (∑ i, d i) + 4 = 5 at cap
    exact Nat.add_right_cancel (show (∑ i, d i) + 4 = 1 + 4 from cap)
  obtain ⟨b,hb⟩ : ∃ b, d b ≠ 0 := by
    by_contra! e
    simp [e] at one
  rw [← Finset.add_sum_erase _ d (Finset.mem_univ b)] at one
  have db := plus b
  change ∃ b, c b = 2 ∧ ∀ i, i ≠ b → c i = 1
  refine ⟨b,by omega,?_⟩
  intro i ne
  have few := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _)
    (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ i⟩)
  rw [plus]
  omega

theorem solo (hy : y ∈ N) (one : count N p (p y) = 1) : Alone N p y := by
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp one
  have key (w) (m : w ∈ N) (e : p w = p y) : w = z :=
    Finset.mem_singleton.mp (hz ▸ (Finset.mem_filter.mpr ⟨m,e⟩ :
      w ∈ N.filter fun v => p v = p y))
  exact fun w m n e => n ((key w m e).trans (key y hy rfl).symm)

theorem supply (h : N.card = 5) (sat : Saturated N p) : 3 ≤ (choices N p).card := by
  obtain ⟨b,_,one⟩ := repeated h sat
  have sub : Finset.univ.erase b ⊆ (choices N p).image p := by
    intro i hi
    obtain ⟨j,f,rfl⟩ := sat i
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr
      ⟨f,solo f (one _ (Finset.mem_erase.mp hi).1)⟩,rfl⟩
  have s := (Finset.card_le_card sub).trans Finset.card_image_le
  rwa [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
    show Fintype.card Ink = 4 by decide] at s

end
end FourColor.Augment.Local.Port.Dual.Persist
