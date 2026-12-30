import Mettapedia.Combinatorics.WitnessRigidity.ArcSampleFormula
import Mettapedia.Combinatorics.WitnessRigidity.SelectiveBankNames

/-!
# One physical payload occurrence per source vertex
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation PrefixFormula PrefixFormula.Form ProbeProjection ProbeProjection.Rows WitnessCut
open scoped Classical

noncomputable section

variable {I W : Type*} [Fintype I] {G : I → I → Prop} {x : Bits I}
variable {m h r : ℕ}

open ArcSample (Arc)

variable {Y Z : Type*} [Fintype Y] [Fintype Z] {n : ℕ}
variable {b : Bank (Arc G) m h} {e : Names G m h ↪ Bits Y}

def required (b : Bank (Arc G) m h) (e : Names G m h ↪ Bits Y) (i : I) (y : Bits Y) :=
  ∃ c, y = e (some c) ∧ uses b i c

theorem need (b : Bank (Arc G) m h) (hh : 0 < h) (c : Cell G m h) :
    ∃ i, uses b i c := by
  rcases c with a|p
  · exact ⟨_,Or.inl rfl⟩
  exact ⟨_,⟨0,hh⟩,Or.inl rfl⟩

omit [Fintype Y] in
theorem eval_iff (hh : 0 < h) (x : Bits I) (y : Bits Y) :
    holds b e x y ↔
      y = e none ∨ ((∃ i, required b e i y) ∧ ∀ i, required b e i y → x i = true) := by
  apply or_congr_right
  constructor
  · rintro ⟨c,rfl,ha⟩
    obtain ⟨i,hi⟩ := need b hh c
    exact ⟨⟨i,c,rfl,hi⟩,fun i hi => ha i (by simpa [required] using hi)⟩
  rintro ⟨⟨_,c,rfl,_⟩,he⟩
  exact ⟨c,rfl,fun i hi => he i ⟨c,rfl,hi⟩⟩

def rowCost (a k : ℕ) := 1 + a * ((1 + k*3)+1)

theorem row_test (b : Bank (Arc G) m h) (e : Names G m h ↪ Bits Y) (i : I) :
    Test (rowCost (Fintype.card (Cell G m h)) (Fintype.card Y)) (required b e i) := by
  let S := univ.filter (uses b i)
  obtain ⟨a,ha,he⟩ := any_test (P := fun c y => y = e (some c)) S
    (fun c _ => equal_test (e (some c)))
  refine ⟨a,ha.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_univ S)) _),?_⟩
  intro y
  simp only [he,S,mem_filter,mem_univ,true_and,required]
  exact exists_congr fun _ => and_comm

def capacity (v a k : ℕ) := budget v k (rowCost a k)

theorem realize (b : Bank (Arc G) m h) (e : Names G m h ↪ Bits Y)
    (hh : 0 < h) (z : Tag Y ↪ Bits Z)
    (hn : capacity (Fintype.card I) (Fintype.card (Cell G m h)) (Fintype.card Y) ≤ n) :
    ∃ (a : Scheme Y I) (p : Wiring I (Address n Z)),
      a.size ≤ n ∧ a.uses = univ.toList ∧ Tracks (holds b e) a ∅ ∧ Narrow 0 a ∅ ∧
      p.Separate univ ∧ ∀ x, dom z n (p.bit x) ∧ ∀ y, sat z n (p.bit x) y ↔ holds b e x y := by
  obtain ⟨a,ha,hu,he⟩ := build (e none) (required b e) (row_test b e)
  have he' (x y) := (he x y).trans (eval_iff (b := b) (e := e) hh x y).symm
  have hd : a.uses.Nodup := by rw [hu];exact nodup_toList _
  obtain ⟨p,hp,h⟩ := wire z (ha.trans hn) hd
  refine ⟨a,p,ha.trans hn,hu,?_,linear_narrow hd,hp,?_⟩
  · intro x u _ y hx
    rw [← he',← he']
    exact iff_of_eq (congrArg (· = true) hx)
  exact fun x => ⟨(h x).1,fun y => ((h x).2 y).trans (he' x y)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
