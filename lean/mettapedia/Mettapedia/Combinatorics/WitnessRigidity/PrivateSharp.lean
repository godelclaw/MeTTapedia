import Mettapedia.Combinatorics.WitnessRigidity.PrivateEnds

/-!
# The small-alphabet obstruction for induced matching decompositions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
open Finset CrossRead RereadGap SkipLaw SkipTrace SkipEdge SkipLoad
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {G : I → I → Prop} {g : ℕ}
variable {L V K : Type*} [Fintype L]
variable {e : Labels G L → V} {F : K → Finset V}
variable {side : I → Bool} {E : ℕ}
variable {C : Type*} {paint : I × I → C} {T : Finset ↥(arcs G)}

variable [Fintype C]

theorem matching_center (hs : ∀ i j, G i j → G j i) (ha : Across G side)
    (hi : ∀ c, Induced G (palette G paint c))
    (ht : g * (Fintype.card C * Fintype.card L ^ 2) < (arcs G).card)
    (d : Labels G L) :
    ∃ b, d ∈ basis (directions G g) (reference G side b) := by
  let f (a : arcs G) := (paint a.val,pattern hs side d a)
  have he : g * Fintype.card (C × (Bool → L)) < Fintype.card ↥(arcs G) := by
    simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool] using ht
  obtain ⟨⟨c,b⟩,hh⟩ := frequent_symbol f he
  have hh' : g < (univ.filter fun a => f a = (c,b)).card := by
    convert hh using 1
    exact congrArg card (by ext; simp)
  refine ⟨b,common_pair hs ha ((hi c).sub ?_) hh' d b ?_⟩
  · intro p hp
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨a.property,congrArg Prod.fst (mem_filter.mp ha').2⟩
  · exact fun _ h => congrArg Prod.snd (mem_filter.mp h).2

theorem matching_obstruction (hs : ∀ i j, G i j → G j i) (ha : Across G side)
    (hi : ∀ c, Induced G (palette G paint c))
    (ht : g * (Fintype.card C * Fintype.card L ^ 2) < (arcs G).card)
    (he : Function.Injective e) :
    ∃ F : (Bool → L) × Fin ((arcs G).card+1) → Finset V,
      ∀ d, ¬ Decodable G g e F d := by
  obtain ⟨F,hF⟩ := anchor_columns (reference G side) he (matching_center hs ha hi ht)
  rw [← Fintype.card_coe]
  exact ⟨F,(fails_iff he).mpr hF⟩

/-- On the dense hosts, the change in scale occurs for the square of the
alphabet size comparable to the gap denominator. -/
theorem host_obstruction {k : ℕ} (h : Host G side paint k) (hn : 0 < Fintype.card I)
    (he : Function.Injective e)
    (hq : Fintype.card C * Fintype.card L ^ 2 ≤ 99 * E) :
    ∃ F : (Bool → L) × Fin ((arcs G).card+1) → Finset V,
      ∀ d, ¬ Decodable G (Fintype.card I/E) e F d := by
  apply matching_obstruction h.sym h.across h.classes _ he
  have hh := Nat.mul_le_mul_left (Fintype.card I/E) hq
  have hv := Nat.div_mul_le_self (Fintype.card I) E
  have hb := h.dense
  rw [show (Fintype.card I/E)*(99*E) = 99*((Fintype.card I/E)*E) by ring] at hh
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
