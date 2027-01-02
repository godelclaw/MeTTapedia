import Mettapedia.Combinatorics.WitnessRigidity.PrefixLayout

/-!
# A common layout for an entire collection of witness tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula
open Finset CrossRead ProbeProjection ProbeProjection.Rows LabelCover
open scoped Classical

noncomputable section

open Form

variable {I A Y R : Type*}

def wire (e : Tag Y ↪ Bits R) (n : ℕ) (a : Scheme Y I) :=
  plan e n (a.word (.inl false))

theorem wire_eval (e : Tag Y ↪ Bits R) {n : ℕ} {a : Scheme Y I}
    (ha : a.size ≤ n) (x : Bits I) :
    dom e n ((wire e n a).bit x) ∧
    ∀ y, sat e n ((wire e n a).bit x) y ↔ a.eval (value x) y = true := by
  have he : (wire e n a).bit x = (a.map (value x)).code e n := by
    rw [wire,realize]
    unfold Form.code
    change _ = pack e n ((a.map (value x)).word (value x (.inl false)))
    rw [word_map]
    rfl
  have hb : (a.map (value x)).size ≤ n := by simpa using ha
  rw [he]
  refine ⟨⟨_,hb,rfl⟩,fun y => ?_⟩
  rw [sat_code hb,eval_map]
  rfl

variable [Fintype I] [Fintype Y]

def commonBudget (v m r : ℕ) := budget v m (r+2) + 4

theorem aligned {r : ℕ} (d : A → Bits Y) (P : A → I → Bits Y → Prop)
    (ht : ∀ u i, Test r (P u i)) :
    ∃ a : A → Scheme Y I, (∀ u v, layout (a u) = layout (a v)) ∧
      ∀ u, (a u).size ≤ commonBudget (Fintype.card I) (Fintype.card Y) r ∧
        (a u).uses = univ.toList ∧
        ∀ x y, (a u).eval (value x) y = true ↔
          y = d u ∨ ((∃ i, P u i y) ∧ ∀ i, P u i y → x i = true) := by
  choose eq he ee using fun u => (equal_test (d u)).exact_length
  choose any ha ea using fun u =>
    (any_test (P := P u) univ (fun i _ => ht u i)).exact_length
  choose T hT eT using fun u i => (ht u i).exact_length
  refine ⟨fun u => compose (T u) (eq u) (any u) univ.toList,?_,?_⟩
  · intro u v
    exact compose_layout ((he u).trans (he v).symm) ((ha u).trans (ha v).symm)
      (fun i => (hT u i).trans (hT v i).symm) _
  · intro u
    refine ⟨?_,?_,?_⟩
    · have hb := guards_size (T := T u) (fun i => (hT u i).le) univ.toList
      simp only [length_toList,card_univ] at hb
      simp only [compose,size,fixed_size,he,ha,commonBudget,budget,card_univ]
      simp only [mul_add,mul_one] at hb ⊢
      omega
    · simp [compose]
    · intro x y
      simp [compose,eval,ee,ea,guards_eval,eT]

theorem fixed_positions [Fintype R] {r n : ℕ} (e : Tag Y ↪ Bits R)
    (d : A → Bits Y) (P : A → I → Bits Y → Prop)
    (ht : ∀ u i, Test r (P u i))
    (hb : commonBudget (Fintype.card I) (Fintype.card Y) r ≤ n) :
    ∃ p : A → Wiring I (Address n R), (∀ u v, (p u).tap = (p v).tap) ∧
      ∀ u, (p u).Separate univ ∧ ∀ x, dom e n ((p u).bit x) ∧
        ∀ y, sat e n ((p u).bit x) y ↔
          y = d u ∨ ((∃ i, P u i y) ∧ ∀ i, P u i y → x i = true) := by
  obtain ⟨a,hl,ha⟩ := aligned d P ht
  refine ⟨fun u => wire e n (a u),fun u v => common_addresses (hl u v) e n,?_⟩
  intro u
  obtain ⟨hs,hu,he⟩ := ha u
  have hn : (a u).uses.Nodup := by rw [hu]; exact nodup_toList _
  refine ⟨separates e n hn,fun x => ?_⟩
  obtain ⟨hd,hx⟩ := wire_eval e (hs.trans hb) x
  exact ⟨hd,fun y => (hx y).trans (he x y)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula
