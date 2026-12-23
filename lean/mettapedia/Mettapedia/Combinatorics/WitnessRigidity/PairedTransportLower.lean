import Mettapedia.Combinatorics.WitnessRigidity.PairedTransportPrice

/-!
# A lower bound for all sufficiently large families of disjoint matchings
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PairedTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport
open scoped Classical


variable {I X : Type*} [Fintype I] [Fintype X] {σ : Palette I X}

def leaves (k r : ℕ) := (k-1)*r+1
def size (k r : ℕ) := k*r+1

def budget (k r : ℕ) :=
  max (size k r) (max (r * (k * leaves k r) + r) (2 * leaves k r))

def numerator (k r : ℕ) : ℝ := ((k : ℝ)-1) * (2*r)

theorem large (h : Simple σ) (hk : 1 < Fintype.card I) {r : ℕ} (hr : 0 < r)
    (hn : budget (Fintype.card I) r ≤ Fintype.card X) :
    ∃ s t : Finset (Bool × X), s.card = size (Fintype.card I) r ∧ s.card = t.card ∧
      numerator (Fintype.card I) r ≤
        (size (Fintype.card I) r : ℝ) * saving (views σ) (uniform s) (uniform t) := by
  obtain ⟨i,j,hij⟩ := Fintype.one_lt_card_iff.mp hk
  let _ := (show Nonempty I from ⟨i⟩)
  obtain ⟨_,hh⟩ := max_le_iff.mp hn
  obtain ⟨ha,hb⟩ := max_le_iff.mp hh
  obtain ⟨a,b,u,v,h₁,h₂,h₃,h₄,hu,hv,hd⟩ := batches σ hij hr le_rfl ha hb
  have he : (group a v).card = size (Fintype.card I) r := by
    rw [group_size,h₁,h₄]
    change r + ((Fintype.card I - 1)*r+1) = Fintype.card I * r + 1
    rw [← add_assoc,add_comm r,← Nat.succ_mul,show (Fintype.card I - 1).succ = Fintype.card I by omega]
  have heq : (group a v).card = (group b u).card := by rw [group_size,group_size,h₁,h₂,h₃,h₄]
  have hs : (group a v).Nonempty := card_pos.mp (by rw [he,size]; omega)
  refine ⟨_,_,he,heq,?_⟩
  have hh := combined h hs heq hu hv hd
  rw [h₁,h₂,he,← two_mul] at hh
  exact hh

def Witness {Y : Type*} [Fintype Y] (d : I → Y → Y → ℝ) (r : ℕ) :=
  ∃ s t : Finset Y, s.Nonempty ∧ s.card = t.card ∧ s.card ≤ budget (Fintype.card I) r ∧
    numerator (Fintype.card I) r ≤
      (size (Fintype.card I) r : ℝ) * saving d (uniform s) (uniform t)

theorem side_group (b : Bool) :
    side X b = uniform (univ.image (Prod.mk b)) := by
  have hi : Function.Injective (Prod.mk b : X → Bool × X) :=
    fun _ _ he => congrArg Prod.snd he
  ext ⟨c,x⟩
  by_cases he : c = b
  · subst c
    simp [side,uniform,mark,card_image_of_injective _ hi]
  simp [side,uniform,mark,he,Ne.symm he]

theorem simple_full [Nonempty X] (h : Simple σ) (hk : 1 < Fintype.card I) :
    saving (views σ) (side X false) (side X true) = (Fintype.card I : ℝ) - 1 := by
  apply (full_saving (Z := fun _ => X) (f := reading σ) (g := reading σ)
    (side_law _) (side_law _) hk).mpr
  refine ⟨same_reading σ,?_⟩
  rintro ⟨b,x⟩ ⟨c,y⟩ hx hy
  cases b <;> cases c <;> simp [side] at hx hy
  exact h.hit _ _ (by simp)


theorem witness [Nonempty X] (h : Simple σ) (hk : 1 < Fintype.card I) {r : ℕ} (hr : 0 < r) :
    Witness (views σ) r := by
  by_cases hn : budget (Fintype.card I) r ≤ Fintype.card X
  · obtain ⟨s,t,hs,he,hu⟩ := large h hk hr hn
    exact ⟨s,t,card_pos.mp (by rw [hs,size]; omega),he,hs.le.trans (le_max_left _ _),hu⟩
  have he := simple_full h hk
  rw [side_group,side_group] at he
  have hi (b : Bool) : Function.Injective (Prod.mk b : X → Bool × X) :=
    fun _ _ he => congrArg Prod.snd he
  refine ⟨univ.image (Prod.mk false),univ.image (Prod.mk true),univ_nonempty.image _,?_,?_,?_⟩
  · simp [card_image_of_injective _ (hi _)]
  · simpa [card_image_of_injective _ (hi _)] using le_of_not_ge hn
  rw [he,mul_comm _ ((Fintype.card I : ℝ)-1)]
  unfold numerator
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (by exact_mod_cast hk.le))
  have hl : 2*r ≤ size (Fintype.card I) r :=
    (Nat.mul_le_mul_right _ hk).trans (Nat.le_succ _)
  exact_mod_cast hl

end Mettapedia.Combinatorics.WitnessRigidity.PairedTransport
