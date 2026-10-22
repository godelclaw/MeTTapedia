import MettapediaFourColor.AnnularCollarNative

/-!
# Moving the last two annular rows into the collar

This is an isomorphism of complete actual graphs, with the left cap and
every earlier row retained literally. It makes collar normalization a
repeatable length reduction, rather than a second unrelated cap example.
-/

namespace FourColor.AnnularCollar

open SimpleGraph CappedAnnulus
set_option backward.isDefEq.respectTransparency false

abbrev Short (A : CapData) (n : ℕ) := CappedAnnulus.Vertex A certified n
abbrev Long (A : CapData) (n : ℕ) :=
  CappedAnnulus.Vertex A CoupledCapTemplates.collapsed (n+2)

def longTail (A : CapData) (n : ℕ) (v : Cap) : Long A n :=
  match position v with
  | .root => .inl (.inr 0)
  | .tip j => .inl (.inr ⟨j.val+1,by change _ < 9; omega⟩)
  | .petal c => .inr (⟨n+2,by omega⟩,c)
  | .outer c => .inr (⟨n+1,by omega⟩,c)

@[simp] theorem longTail_place (A : CapData) (n : ℕ) (p : Place) :
    longTail A n (ofPlace p) = match p with
      | .root => .inl (.inr 0)
      | .tip j => .inl (.inr ⟨j.val+1,by change _ < 9; omega⟩)
      | .petal c => .inr (⟨n+2,by omega⟩,c)
      | .outer c => .inr (⟨n+1,by omega⟩,c) := by
  simp only [longTail,position_ofPlace]

def toLong (A : CapData) (n : ℕ) : Short A n → Long A n
  | .inl (.inl v) => .inl (.inl v)
  | .inl (.inr v) => longTail A n v
  | .inr (i,c) => .inr (i.castAdd 2,c)

def fromLong (A : CapData) (n : ℕ) : Long A n → Short A n
  | .inl (.inl v) => .inl (.inl v)
  | .inl (.inr v) => .inl (.inr ⟨v.val,by have : v.val < 9 := v.isLt; change _ < 41; omega⟩)
  | .inr (i,c) => if earlier : i.val ≤ n then .inr (⟨i.val,by omega⟩,c)
      else if i.val = n+1 then .inl (.inr (outer c)) else .inl (.inr (petal c))

theorem from_tail (A : CapData) (n : ℕ) (v : Cap) :
    fromLong A n (longTail A n v) = .inl (.inr v) := by
  rw [← ofPlace_position v]
  generalize position v = p
  rw [longTail_place]
  cases p with
  | root => rfl
  | tip j => rfl
  | petal c => simp [fromLong,ofPlace]
  | outer c => simp [fromLong,ofPlace]

theorem short_roundtrip (A : CapData) (n : ℕ) (v : Short A n) :
    fromLong A n (toLong A n v) = v := by
  rcases v with (v | v) | ⟨i,c⟩
  · rfl
  · exact from_tail A n v
  · have earlier : i.val ≤ n := by have := i.isLt; omega
    simp [toLong,fromLong,earlier]

theorem tail_small (A : CapData) (n : ℕ) (v : Fin 9) :
    longTail A n ⟨v.val,by omega⟩ = .inl (.inr v) := by
  fin_cases v <;> rfl

theorem long_roundtrip (A : CapData) (n : ℕ) (v : Long A n) :
    toLong A n (fromLong A n v) = v := by
  rcases v with (v | v) | ⟨i,c⟩
  · rfl
  · exact tail_small A n v
  · by_cases earlier : i.val ≤ n
    · simp [fromLong,toLong,earlier]
    · by_cases next : i.val = n+1
      · simp only [fromLong]
        rw [dite_eq_right earlier,ite_eq_left next]
        change longTail A n (outer c) = .inr (i,c)
        rw [show outer c = ofPlace (.outer c) from rfl,longTail_place]
        exact congrArg (fun j : Row (n+2) => (Sum.inr (j,c) : Long A n)) (Fin.ext next.symm)
      · have last : i.val = n+2 := by have := i.isLt; omega
        simp only [fromLong]
        rw [dite_eq_right earlier,ite_eq_right next]
        change longTail A n (petal c) = .inr (i,c)
        rw [show petal c = ofPlace (.petal c) from rfl,longTail_place]
        exact congrArg (fun j : Row (n+2) => (Sum.inr (j,c) : Long A n)) (Fin.ext last.symm)

theorem small_graph : ∀ u v : Fin 9,
    CoupledCapTemplates.collapsed.graph.Adj u v ↔
      (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) := by decide +kernel
theorem small_attach : ∀ u : Fin 9, ∀ c : Column,
    CoupledCapTemplates.collapsed.attach true u c ↔
      u = 0 ∨ c.val = 2*(u.val-1) ∨ c.val = 2*(u.val-1)+1 := by decide +kernel
theorem small_root_attach : ∀ c : Column,
    CoupledCapTemplates.collapsed.attach true 0 c := by decide +kernel
theorem small_tip_attach : ∀ j : Small, ∀ c : Column,
    CoupledCapTemplates.collapsed.attach true ⟨j.val+1,by change _ < 9; omega⟩ c ↔
      c = first j ∨ c = first j+1 := by decide +kernel
theorem collar_attach_root : ∀ c : Column, ¬certified.attach true 0 c := by decide +kernel
theorem collar_attach_tip : ∀ j : Small, ∀ c : Column,
    ¬certified.attach true (tip j) c := by decide +kernel
theorem collar_attach_petal : ∀ d c : Column,
    ¬certified.attach true (petal d) c := by decide +kernel
theorem collar_attach_outer : ∀ d c : Column,
    certified.attach true (outer d) c ↔ c = d ∨ c = d+1 := by decide +kernel

theorem tail_adj (A : CapData) (n : ℕ) (u v : Cap) :
    (CappedAnnulus.graph A CoupledCapTemplates.collapsed (n+2)).Adj
      (longTail A n u) (longTail A n v) ↔ graph.Adj u v := by
  rw [← ofPlace_position u,← ofPlace_position v]
  generalize position u = p
  generalize position v = q
  rw [longTail_place,longTail_place,adj_ofPlace]
  cases p <;> cases q <;>
    simp [placeAdj,CappedAnnulus.graph,CappedAnnulus.adjacent,capAdj,
      CappedAnnulus.attach,rowAdj,endpoint,small_graph,small_root_attach,small_tip_attach,
      Fin.ext_iff,-Fin.val_eq_zero_iff]

theorem tail_row (A : CapData) (n : ℕ) (v : Cap) (i : Row n) (c : Column) :
    (CappedAnnulus.graph A CoupledCapTemplates.collapsed (n+2)).Adj
      (longTail A n v) (.inr (i.castAdd 2,c)) ↔
      i.val = n ∧ certified.attach true v c := by
  have bound := i.isLt
  rw [← ofPlace_position v]
  generalize position v = p
  rw [longTail_place]
  cases p <;>
    simp [ofPlace,CappedAnnulus.graph,CappedAnnulus.adjacent,
      endpoint,rowAdj,Fin.ext_iff,collar_attach_root,collar_attach_tip,
      collar_attach_petal,collar_attach_outer,-Fin.val_eq_zero_iff] <;> omega

theorem tail_left (A : CapData) (n : ℕ) (u : CappedAnnulus.Cap A) (v : Cap) :
    ¬(CappedAnnulus.graph A CoupledCapTemplates.collapsed (n+2)).Adj
      (.inl (.inl u)) (longTail A n v) := by
  rw [← ofPlace_position v]
  generalize position v = p
  rw [longTail_place]
  cases p <;> simp [CappedAnnulus.graph,CappedAnnulus.adjacent,endpoint]

def reassociation (A : CapData) (n : ℕ) :
    CappedAnnulus.graph A certified n ≃g
      CappedAnnulus.graph A CoupledCapTemplates.collapsed (n+2) where
  toEquiv := ⟨toLong A n,fromLong A n,short_roundtrip A n,long_roundtrip A n⟩
  map_rel_iff' := by
    rintro ((u | u) | ⟨i,c⟩) ((v | v) | ⟨j,d⟩)
    · rfl
    · exact ⟨fun h => (tail_left A n u v h).elim,False.elim⟩
    · rfl
    · exact ⟨fun h => (tail_left A n v u h.symm).elim,False.elim⟩
    · exact tail_adj A n u v
    · exact tail_row A n u j d
    · rfl
    · exact ((CappedAnnulus.graph A CoupledCapTemplates.collapsed (n+2)).adj_comm _ _).trans
        (tail_row A n v i c)
    · change rowAdj (i.castAdd 2,c) (j.castAdd 2,d) ↔ rowAdj (i,c) (j,d)
      simp only [rowAdj,Fin.castAdd_inj,Fin.val_castAdd]

end FourColor.AnnularCollar
