import MettapediaFourColor.TwoTipFanPreparation

/-!
# Two arbitrary paired paths share one hub and one complete exterior

The two paths run in opposite directions between the same retained tips.
Their colouring witnesses use one hub colour and exactly the same whole
exterior field. Distinct tip colours supply both path reconstructions at
once, independently of either path length.
-/
namespace FourColor.TwoTipPairedFan

open SimpleGraph Color PairedFanReconstruction
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

abbrev Vertex (V : Type*) (m n : ℕ) := V ⊕ Option (Petal m ⊕ Petal n)

private theorem row_symm {m : ℕ} (p q : Petal m) : row p q → row q p := by
  rcases p with ⟨i,l⟩
  rcases q with ⟨j,r⟩
  cases l <;> cases r <;> simp only [row,eq_comm]
  all_goals tauto

variable {V : Type*} {m n : ℕ} (H : SimpleGraph V) (a b : V)
  (hatA : Fin (m + 1) → V) (freeA : Fin m → V)
  (hatB : Fin (n + 1) → V) (freeB : Fin n → V)

def graph : SimpleGraph (Vertex V m n) where
  Adj
    | .inl u,.inl v => H.Adj u v
    | .inl v,.inr none | .inr none,.inl v => v = a ∨ v = b
    | .inl v,.inr (some (.inl p)) | .inr (some (.inl p)),.inl v =>
      v ∈ attachments a b hatA freeA p
    | .inl v,.inr (some (.inr p)) | .inr (some (.inr p)),.inl v =>
      v ∈ attachments b a hatB freeB p
    | .inr none,.inr (some _) | .inr (some _),.inr none => True
    | .inr none,.inr none => False
    | .inr (some (.inl p)),.inr (some (.inl q)) => row p q
    | .inr (some (.inr p)),.inr (some (.inr q)) => row p q
    | .inr (some (.inl _)),.inr (some (.inr _)) => False
    | .inr (some (.inr _)),.inr (some (.inl _)) => False
  symm := ⟨by
    rintro (u | (_ | (p | p))) (v | (_ | (q | q))) edge
    all_goals first | exact edge | exact H.adj_symm edge | exact row_symm _ _ edge⟩
  loopless := ⟨by
    rintro (v | (_ | (p | p))) edge
    · exact H.loopless.irrefl _ edge
    · exact edge
    · rcases p with ⟨i,l⟩; cases l <;> exact edge
    · rcases p with ⟨i,l⟩; cases l <;> exact edge⟩

noncomputable section

def fill (C : H.Coloring Color) (hub : Color) (leftA rightA : Fin m → Color)
    (leftB rightB : Fin n → Color) (atA : C a ≠ hub) (atB : C b ≠ hub)
    (hatsA : ∀ i, C (hatA i) = hub) (hatsB : ∀ i, C (hatB i) = hub)
    (pathA : FanDominoRepair.PathColours hub (C b) (C a) (C ∘ freeA) leftA rightA)
    (pathB : FanDominoRepair.PathColours hub (C a) (C b) (C ∘ freeB) leftB rightB) :
    (graph H a b hatA freeA hatB freeB).Coloring Color := by
  let first := PairedFanReconstruction.fill H a a b hatA freeA C hub leftA rightA
    atA atA atB hatsA pathA
  let second := PairedFanReconstruction.fill H b b a hatB freeB C hub leftB rightB
    atB atB atA hatsB pathB
  let value : Vertex V m n → Color
    | .inl v => C v
    | .inr none => hub
    | .inr (some (.inl p)) => first (.inr (some p))
    | .inr (some (.inr p)) => second (.inr (some p))
  have proper : ∀ x y, (graph H a b hatA freeA hatB freeB).Adj x y → value x ≠ value y := by
    rintro (u | (_ | (p | p))) (v | (_ | (q | q))) edge
    · exact C.valid edge
    · rcases edge with rfl | rfl
      · exact atA
      · exact atB
    · exact first.valid (show (target H a a b hatA freeA).Adj
        (.inl u) (.inr (some q)) from edge)
    · exact second.valid (show (target H b b a hatB freeB).Adj
        (.inl u) (.inr (some q)) from edge)
    · rcases edge with rfl | rfl
      · exact atA.symm
      · exact atB.symm
    · exact edge.elim
    · exact first.valid (show (target H a a b hatA freeA).Adj
        (.inr none) (.inr (some q)) from edge)
    · exact second.valid (show (target H b b a hatB freeB).Adj
        (.inr none) (.inr (some q)) from edge)
    · exact first.valid (show (target H a a b hatA freeA).Adj
        (.inr (some p)) (.inl v) from edge)
    · exact first.valid (show (target H a a b hatA freeA).Adj
        (.inr (some p)) (.inr none) from edge)
    · exact first.valid edge
    · exact edge.elim
    · exact second.valid (show (target H b b a hatB freeB).Adj
        (.inr (some p)) (.inl v) from edge)
    · exact second.valid (show (target H b b a hatB freeB).Adj
        (.inr (some p)) (.inr none) from edge)
    · exact edge.elim
    · exact second.valid edge
  exact .mk value (fun edge => proper _ _ edge)

theorem fill_exterior (C : H.Coloring Color) (hub : Color) (leftA rightA : Fin m → Color)
    (leftB rightB : Fin n → Color) (atA : C a ≠ hub) (atB : C b ≠ hub)
    (hatsA : ∀ i, C (hatA i) = hub) (hatsB : ∀ i, C (hatB i) = hub)
    (pathA : FanDominoRepair.PathColours hub (C b) (C a) (C ∘ freeA) leftA rightA)
    (pathB : FanDominoRepair.PathColours hub (C a) (C b) (C ∘ freeB) leftB rightB) (v : V) :
    fill H a b hatA freeA hatB freeB C hub leftA rightA leftB rightB atA atB
      hatsA hatsB pathA pathB (.inl v) = C v := rfl

theorem reconstruct (C : H.Coloring Color) (hub : Color)
    (atA : C a ≠ hub) (atB : C b ≠ hub)
    (hatsA : ∀ i, C (hatA i) = hub) (hatsB : ∀ i, C (hatB i) = hub)
    (different : C a ≠ C b) :
    ∃ F : (graph H a b hatA freeA hatB freeB).Coloring Color,
      (∀ v, F (.inl v) = C v) ∧ F (.inr none) = hub := by
  obtain ⟨leftA,rightA,pathA⟩ := FanDominoRepair.reconstruct hub (C b) (C a)
    (C ∘ freeA) atB (Or.inl different.symm)
  obtain ⟨leftB,rightB,pathB⟩ := FanDominoRepair.reconstruct hub (C a) (C b)
    (C ∘ freeB) atA (Or.inl different)
  exact ⟨fill H a b hatA freeA hatB freeB C hub leftA rightA leftB rightB atA atB
    hatsA hatsB pathA pathB,fun _ => rfl,rfl⟩

end
end FourColor.TwoTipPairedFan
