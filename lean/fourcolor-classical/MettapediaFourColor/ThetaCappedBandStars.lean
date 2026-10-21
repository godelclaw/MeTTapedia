import MettapediaFourColor.ThetaCappedBand
import MettapediaFourColor.GraphRotationRows

/-!
# Complete cyclic stars for every coupled-cap annulus

The cap stars are finite geometric templates. Every annular vertex has
the same six-position rotation, with its end neighbours supplied by the
actual cap boundary. Length occurs only in the row coordinates.
-/

namespace FourColor.ThetaCappedBand

open SimpleGraph

set_option backward.isDefEq.respectTransparency false

private def memberDecision {α : Type*} [DecidableEq α] (x : α) :
    (xs : List α) → Decidable (x ∈ xs)
  | [] => .isFalse (by simp)
  | y :: ys => by
    letI := memberDecision x ys
    exact decidable_of_iff (x = y ∨ x ∈ ys) List.mem_cons.symm

local instance {α : Type*} [DecidableEq α] (x : α) (xs : List α) : Decidable (x ∈ xs) :=
  memberDecision x xs

def decodeCap (v : ThetaWheelFiveSevenExample.V) : Cap true ⊕ Column :=
  if v.val < 56 then .inl ⟨v.val % 28,Nat.mod_lt _ (by decide +kernel)⟩
  else .inr ⟨v.val - 56,by have := v.isLt; omega⟩

def portColumn (v : Cap false) : Column := ⟨2 * (v.val - 1),by
  have bound : v.val < 9 := v.isLt
  omega⟩

def poleTemplate : List (Cap false ⊕ Column) :=
  (List.finRange 8).flatMap fun j =>
    [.inr ⟨2 * j.val,by omega⟩,
     .inl ⟨j.val + 1,by change _ < 9; omega⟩,
     .inr ⟨2 * j.val + 1,by omega⟩]

def capTemplate : (full : Bool) → Bool → Cap full → List (Cap full ⊕ Column)
  | true,side,v => (ThetaWheelFiveSevenExample.star (originalCap side v)).map decodeCap
  | false,side,v =>
    let base := if v = 0 then poleTemplate
      else [.inl 0,.inr (portColumn v),.inr (portColumn v + 1)]
    if side then base.reverse else base

theorem cap_template_nodup : ∀ full side : Bool, ∀ v : Cap full,
    (capTemplate full side v).Nodup := by decide +kernel

theorem cap_template_caps : ∀ full side : Bool, ∀ u v : Cap full,
    .inl v ∈ capTemplate full side u ↔ capAdj full u v := by
  intro full
  cases full <;> decide +kernel

theorem cap_template_row : ∀ full side : Bool, ∀ u : Cap full, ∀ c : Column,
    .inr c ∈ capTemplate full side u ↔ attach full side u c := by
  intro full
  cases full <;> decide +kernel

def flipColumn (c : Column) : Column := ⟨15 - c.val,by omega⟩

def fullBoundary (c : Column) : Cap true × Cap true :=
  if c.val % 2 = 0 then
    (⟨20 + c.val / 2,by change _ < 28; omega⟩,⟨12 + c.val / 2,by change _ < 28; omega⟩)
  else (⟨12 + (c.val / 2 + 1) % 8,by change _ < 28; omega⟩,
        ⟨20 + c.val / 2,by change _ < 28; omega⟩)

def boundary : (full : Bool) → Bool → Column → Cap full × Cap full
  | true,side,c => fullBoundary (if side then flipColumn c else c)
  | false,side,c =>
    let j : Cap false := ⟨c.val / 2 + 1,by change _ < 9; omega⟩
    if side then (if c.val % 2 = 0 then (0,j) else (j,0))
    else (if c.val % 2 = 0 then (j,0) else (0,j))

theorem boundary_distinct : ∀ full side : Bool, ∀ c : Column,
    (boundary full side c).1 ≠ (boundary full side c).2 := by decide +kernel

theorem boundary_adjacent : ∀ full side : Bool, ∀ u : Cap full, ∀ c : Column,
    (u = (boundary full side c).1 ∨ u = (boundary full side c).2) ↔ attach full side u c := by
  decide +kernel

def liftLeft (left right : Bool) (n : ℕ) : Cap left ⊕ Column → Vertex left right n
  | .inl v => .inl (.inl v)
  | .inr c => .inr (0,c)

def liftRight (left right : Bool) (n : ℕ) : Cap right ⊕ Column → Vertex left right n
  | .inl v => .inl (.inr v)
  | .inr c => .inr (⟨n,by omega⟩,c)

theorem liftLeft_injective (left right : Bool) (n : ℕ) :
    Function.Injective (liftLeft left right n) := by
  rintro (u | c) (v | d) same <;> simp_all [liftLeft]

theorem liftRight_injective (left right : Bool) (n : ℕ) :
    Function.Injective (liftRight left right n) := by
  rintro (u | c) (v | d) same <;> simp_all [liftRight]

def front (left right : Bool) (n : ℕ) (i : Row n) (c : Column) :
    Vertex left right n × Vertex left right n :=
  if further : i.val < n then
    (.inr (⟨i.val + 1,by omega⟩,c + 15),.inr (⟨i.val + 1,by omega⟩,c))
  else (.inl (.inr (boundary right true c).1),.inl (.inr (boundary right true c).2))

def back (left right : Bool) (n : ℕ) (i : Row n) (c : Column) :
    Vertex left right n × Vertex left right n :=
  if earlier : 0 < i.val then
    (.inr (⟨i.val - 1,by omega⟩,c + 1),.inr (⟨i.val - 1,by omega⟩,c))
  else (.inl (.inl (boundary left false c).1),.inl (.inl (boundary left false c).2))

def annularStar (left right : Bool) (n : ℕ) (i : Row n) (c : Column) : List (Vertex left right n) :=
  [.inr (i,c + 15),(front left right n i c).1,(front left right n i c).2,
   .inr (i,c + 1),(back left right n i c).1,(back left right n i c).2]

def star (left right : Bool) (n : ℕ) : Vertex left right n → List (Vertex left right n)
  | .inl (.inl v) => (capTemplate left false v).map (liftLeft left right n)
  | .inl (.inr v) => (capTemplate right true v).map (liftRight left right n)
  | .inr (i,c) => annularStar left right n i c

theorem mem_left_template (left right : Bool) (n : ℕ) (xs : List (Cap left ⊕ Column))
    (v : Vertex left right n) : v ∈ xs.map (liftLeft left right n) ↔
      match v with
      | .inl (.inl w) => .inl w ∈ xs
      | .inl (.inr _) => False
      | .inr (i,c) => i.val = 0 ∧ .inr c ∈ xs := by
  rcases v with (v | v) | ⟨i,c⟩ <;>
    simp [List.mem_map,Sum.exists,liftLeft,eq_comm,and_comm]

theorem mem_right_template (left right : Bool) (n : ℕ) (xs : List (Cap right ⊕ Column))
    (v : Vertex left right n) : v ∈ xs.map (liftRight left right n) ↔
      match v with
      | .inl (.inl _) => False
      | .inl (.inr w) => .inl w ∈ xs
      | .inr (i,c) => i.val = n ∧ .inr c ∈ xs := by
  rcases v with (v | v) | ⟨i,c⟩
  · simp [List.mem_map,Sum.exists,liftRight]
  · simp [List.mem_map,Sum.exists,liftRight]
  · have same : (⟨n,by omega⟩ : Row n) = i ↔ i.val = n := by
      rw [Fin.ext_iff]
      exact eq_comm
    simp [List.mem_map,Sum.exists,liftRight,same,and_comm]

theorem cycle_columns : ∀ c d : Column,
    (cycleGraph 16).Adj c d ↔ d = c + 15 ∨ d = c + 1 := by decide +kernel

theorem column_step : ∀ c d : Column, c = d + 1 ↔ d = c + 15 := by decide +kernel

theorem forward_columns : ∀ c d : Column,
    (c = d ∨ c = d + 1) ↔ d = c + 15 ∨ d = c := by decide +kernel

theorem annular_star_adj (left right : Bool) (n : ℕ) (i : Row n) (c : Column)
    (w : Vertex left right n) : w ∈ annularStar left right n i c ↔
      (graph left right n).Adj (.inr (i,c)) w := by
  have bound := i.isLt
  rcases w with (v | v) | ⟨j,d⟩
  · by_cases further : i.val < n <;> by_cases earlier : 0 < i.val <;>
      simp [annularStar,front,back,further,earlier,graph,adjacent,endpoint,
        boundary_adjacent,-Fin.val_eq_zero_iff] <;> omega
  · by_cases further : i.val < n <;> by_cases earlier : 0 < i.val <;>
      simp [annularStar,front,back,further,earlier,graph,adjacent,endpoint,
        boundary_adjacent,-Fin.val_eq_zero_iff] <;> omega
  · have other := j.isLt
    have row_equal (a b : Row n) : (a = b) ↔ a.val = b.val := Fin.ext_iff
    have forward := forward_columns c d
    have next_index : (i.val + 1 = j.val) ↔ i.val < n ∧ j.val = i.val + 1 := by omega
    have prev_index : (j.val + 1 = i.val) ↔ 0 < i.val ∧ j.val = i.val - 1 := by omega
    have same_index : (i.val = j.val) ↔ j.val = i.val := eq_comm
    by_cases further : i.val < n <;> by_cases earlier : 0 < i.val <;>
      simp only [annularStar,List.mem_cons,List.not_mem_nil,or_false,
        front,back,further,earlier,ite_true,ite_false,dite_true,dite_false,graph,adjacent,rowAdj,
        Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,Prod.mk.injEq,
        cycle_columns,forward,row_equal] <;>
      rw [next_index,prev_index,same_index] <;>
      simp only [further,earlier,true_and,false_and,false_or,or_false] <;>
      clear row_equal forward bound other next_index prev_index same_index further earlier <;>
      tauto

theorem annular_star_nodup (left right : Bool) (n : ℕ) (i : Row n) (c : Column) :
    (annularStar left right n i c).Nodup := by
  have bound := i.isLt
  have left_pair := boundary_distinct left false c
  have right_pair := boundary_distinct right true c
  have columns : c + 15 ≠ c + 1 := (by decide +kernel : ∀ c : Column, c + 15 ≠ c + 1) c
  have prev_self : c + 15 ≠ c := (by decide +kernel : ∀ c : Column, c + 15 ≠ c) c
  have next_self : c + 1 ≠ c := (by decide +kernel : ∀ c : Column, c + 1 ≠ c) c
  by_cases further : i.val < n <;> by_cases earlier : 0 < i.val <;>
    simp only [annularStar,front,back,further,earlier,ite_true,ite_false,dite_true,dite_false,
      List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil,
      Sum.inr.injEq,Sum.inl.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,
      Prod.mk.injEq,not_or,not_false_eq_true,and_true,true_and,or_false] <;>
    simp_all only [Ne,Fin.ext_iff,Fin.val_mk,not_false_eq_true,and_true,true_and] <;> omega

theorem star_adjacent (left right : Bool) (n : ℕ) (u v : Vertex left right n) :
    v ∈ star left right n u ↔ (graph left right n).Adj u v := by
  rcases u with (u | u) | ⟨i,c⟩
  · rw [star,mem_left_template]
    rcases v with (v | v) | ⟨j,d⟩
    · exact cap_template_caps left false u v
    · rfl
    · exact and_congr Iff.rfl (cap_template_row left false u d)
  · rw [star,mem_right_template]
    rcases v with (v | v) | ⟨j,d⟩
    · rfl
    · exact cap_template_caps right true u v
    · exact and_congr Iff.rfl (cap_template_row right true u d)
  · exact annular_star_adj left right n i c v

theorem star_nodup (left right : Bool) (n : ℕ) (u : Vertex left right n) :
    (star left right n u).Nodup := by
  rcases u with (u | u) | ⟨i,c⟩
  · exact List.Nodup.map (liftLeft_injective left right n) (cap_template_nodup left false u)
  · exact List.Nodup.map (liftRight_injective left right n) (cap_template_nodup right true u)
  · exact annular_star_nodup left right n i c

def rows (left right : Bool) (n : ℕ) : GraphRotationRows.Rows (graph left right n) :=
  ⟨star left right n,star_nodup left right n,star_adjacent left right n⟩

end FourColor.ThetaCappedBand
