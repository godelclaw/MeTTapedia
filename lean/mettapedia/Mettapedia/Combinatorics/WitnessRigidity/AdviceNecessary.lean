import Mettapedia.Combinatorics.WitnessRigidity.IsolationBarrier
import Mettapedia.Combinatorics.WitnessRigidity.AdviceValid

/-!
# Valid lists obstructing every directed decoding at the given width
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead ProbeProjection ProbeProjection.Rows Isolation LabelCover PrefixFormula PrefixFormula.Scale
open scoped Classical

noncomputable section

variable {I : Type} {Y R K L : Type*} [Fintype R]
variable {s : Finset (Bits I)} {T : I → Finset L} {b k t : ℕ}

variable {m : ℕ} {e : Tag Y ↪ Bits R} {F : K → Finset (Bits Y)}

theorem small_guard (hp : Proper s) (h : DirectedFormula s e b F) :
    ∃ d, ∀ j, d ∈ F j → (basis s).card < (F j).card := by
  obtain ⟨d,p,_,_,hr,hd⟩ := h
  obtain ⟨g,hg⟩ := hr.spans ⟨_,hp⟩ hd
  refine ⟨d,fun j hj => ?_⟩
  rcases (basis s).eq_empty_or_nonempty with h|h
  · rw [h,card_empty]
    exact card_pos.mpr ⟨_,hj⟩
  have : Nonempty ↥(basis s) := nonempty_coe_sort.mpr h
  rw [← Fintype.card_coe]
  exact obstruction (hg.total (Classical.arbitrary _)) hj

theorem guard_obstruction {J : Type*} {H : J → Finset (Bits Y)}
    (hp : Proper s) (hh : PartitionCover F m) (hm : m ≤ (basis s).card) :
    ¬ DirectedFormula s e b (Sum.elim F H) := by
  intro h
  obtain ⟨d,hd⟩ := small_guard hp h
  obtain ⟨j,hj⟩ := hh.1 d
  exact (hd (.inl j) hj).not_ge ((hh.2 j).trans hm)

def validityCost (n B : ℕ) := (n+2)*(8*(B+1))

abbrev Guarded (n B k : ℕ) := Fin (k - validityCost n B) ⊕ Menu n B

theorem guarded_list {n B : ℕ} (e : Tag (Fin n) ↪ Bits R)
    (hb : b * (Fintype.card R + 1) ≤ B) (hk : validityCost n B ≤ k)
    (hm : 2^n ≤ (k - validityCost n B)*m) :
    Fintype.card (Guarded n B k) = k ∧
    ∃ F : Guarded n B k → Finset (Bits (Fin n)), Valid (sat e b) F ∧
      ∀ {I : Type} [Fintype I] {s : Finset (Bits I)}, Proper s → m ≤ (basis s).card →
        ¬ DirectedFormula s e b F := by
  have hx : Fintype.card (Bits (Address b R)) ≤ 2^B := by
    simpa [Bits,Address,Fintype.card_option] using (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
  have he := Isolation.universal hx (sat e b)
  rw [Fintype.card_fin] at he
  obtain ⟨H,_,hh⟩ := he
  have hr : Fintype.card (Bits (Fin n)) ≤ Fintype.card (Fin (k - validityCost n B))*m := by
    simpa [Bits] using hm
  obtain ⟨F,hF⟩ := partition hr
  refine ⟨?_,Sum.elim F H,extend_valid hh F,fun h => guard_obstruction h hF⟩
  simp only [Guarded,Menu,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  exact Nat.sub_add_cancel hk

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
