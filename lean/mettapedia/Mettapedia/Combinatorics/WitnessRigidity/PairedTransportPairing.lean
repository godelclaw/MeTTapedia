import Mettapedia.Combinatorics.WitnessRigidity.PairedTransportEmbedding

/-!
# Recovering perfect matchings from two-element observation cells
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PairedTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport
open scoped Classical


open ObservationLaw

variable {X Z : Type*} [Fintype X] {p q : X → ℝ} {f : X → Z}

def Pairs (f : X → Z) := ∀ x y z, x ≠ y → x ≠ z → f x = f y → f x = f z → y = z

theorem partner (hp : Law p) (hq : Law q) (h : Equal p q f f) (x : live p) :
    ∃ y : live q, f x.val = f y.val := by
  obtain ⟨π,hπ,hh⟩ := (equal_iff hp.nn hq.nn).mp h
  obtain ⟨y,hy⟩ := next_row hπ x.val (mem_filter.mp x.property).2
  exact ⟨⟨y,mem_filter.mpr ⟨mem_univ _,hy.trans_le (hπ.le_col _ _)⟩⟩,hh _ _ hy⟩

theorem different_sides (ha : Apart p q) (x : live p) (y : live q) : x.val ≠ y.val := by
  intro he
  exact ha y.val (he ▸ (mem_filter.mp x.property).2) (mem_filter.mp y.property).2

theorem single_side (hp : Law p) (hq : Law q) (h : Equal p q f f)
    (ha : Apart p q) (hf : Pairs f) :
    Function.Injective (fun x : live p => f x.val) := by
  intro x z he
  obtain ⟨y,hy⟩ := partner hp hq h x
  exact Subtype.ext (hf y.val x.val z.val (different_sides ha x y).symm
    (different_sides ha z y).symm hy.symm (hy.symm.trans he))

theorem bijection (hp : Law p) (hq : Law q) (h : Equal p q f f)
    (hl : Function.Injective (fun x : live p => f x.val))
    (hr : Function.Injective (fun x : live q => f x.val)) :
    ∃ e : live p ≃ live q, ∀ x : live p, f x.val = f (e x).val := by
  choose e he using partner hp hq h
  have hb : Function.Bijective e := by
    constructor
    · intro x z hx
      exact hl (show f x.val = f z.val by rw [he x,he z,hx])
    intro y
    obtain ⟨x,hx⟩ := partner hq hp h.symm y
    exact ⟨x,hr ((he x).symm.trans hx.symm)⟩
  exact ⟨Equiv.ofBijective e hb,he⟩

theorem inhabited_support (hp : Law p) : Nonempty (live p) := by
  by_contra hn
  have hh (x : X) (_ : x ∈ univ) : p x ≤ 0 := le_of_not_gt fun h =>
    hn ⟨⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩⟩
  exact one_pos.not_ge (hp.total ▸ sum_nonpos hh)

end Mettapedia.Combinatorics.WitnessRigidity.PairedTransport
