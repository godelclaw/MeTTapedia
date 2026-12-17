import MettapediaFourColor.LocalEscortTrim

/-!
# Extending a partial commitment

First keep the old matching wherever the new mandatory edges
allow it. Then discard optional edges outside the target until
their number meets the allowance. Finally add compatible target
edges only as far as needed to make the step strict.
-/
namespace FourColor.Augment.Local.Escort
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G M N A B D H : SimpleGraph V} {p q : V → F2} {x y : V}

variable [Fintype V] {d : ℕ}

theorem triangle (A B D : SimpleGraph V) :
    size (A \ D) ≤ size (A \ B) + size (B \ D) := by
  classical
  rw [weight,weight,weight]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  rintro ⟨i,j⟩ h
  have e : (A \ D).Adj i j := mem_edgeFinset.mp h
  by_cases b : B.Adj i j
  · exact Finset.mem_union.mpr (.inr (mem_edgeFinset.mpr ⟨b,e.2⟩))
  exact Finset.mem_union.mpr (.inl (mem_edgeFinset.mpr ⟨e.1,b⟩))

theorem fill (a : State G A p) (n : PairingChange G N) (lo : size A ≤ d)
    (hi : d + size (A \ N) ≤ size N) :
    ∃ B, State G B p ∧ A ≤ B ∧ size B = d ∧ size (B \ N) ≤ size (A \ N) := by
  let R := pad A N
  have ar : A ≤ R := fun _ _ h => .inl h
  have eq : R \ N = A \ N := by
    ext i j
    exact ⟨fun h => ⟨Or.resolve_right h.1 (fun t => h.2 t.1),h.2⟩,
      fun h => ⟨ar h.1,h.2⟩⟩
  have loss : size (N \ R) ≤ 2 * size (A \ N) := right_loss n A
  have x := divide N R
  rw [inf_comm] at x
  have y := divide R N
  rw [eq] at y
  obtain ⟨B,h,l,r⟩ := between ar lo (by omega)
  refine ⟨B,⟨?_,?_,fun i j e k => a.signs e (fun b => k (h b))⟩,h,r,
    mono (fun _ _ e => ?_)⟩
  · intro i j e
    exact Or.elim (l e) (fun z => a.sub z) (fun z => n.sub z.1)
  · intro i j k e f
    rcases l e with b|b <;> rcases l f with c|c
    · exact a.unique b c
    · exact Classical.byContradiction fun t => c.2 (.inl ⟨_,b,t⟩)
    · exact Classical.byContradiction fun t => b.2 (.inl ⟨_,c,Ne.symm t⟩)
    exact n.unique b.1 c.1
  rw [← eq]
  exact ⟨l e.1,e.2⟩

theorem keep (m : PairingChange G M) (g : Good G q)
    (budget : size M + size (M \ N) ≤ size N)
    (o : Offer M N (req G q) d) :
    ∃ Y, State G Y q ∧ size (Y \ N) ≤ d ∧ size (M \ Y) ≤ 14 ∧
      size Y + size (Y \ N) ≤ size N ∧ size Y ≤ size M + 2 := by
  let J := req G q
  let R := pad J M
  have a : State G R q := pad_state g m
  have price := o.new
  have near := o.near
  have room := o.room
  change size (J \ M) + _ ≤ _ at price
  have x : size (M \ R) ≤ 2 * size (J \ M) := right_loss m J
  have y : size (R \ M) ≤ size (J \ M) := by
    refine mono ?_
    rintro i j ⟨l,n⟩
    exact ⟨Or.resolve_right l (fun z => n z.1),n⟩
  have z := (triangle R M N).trans (Nat.add_le_add_right y _)
  obtain ⟨Y,l,t,k,b⟩ := trim (forced a) o.limit
  have v : State G Y q :=
    ⟨t.trans a.sub,fun _ _ _ e f => a.unique (t e) (t f),
      fun _ _ e h u => h (l ⟨e,u⟩)⟩
  have u := triangle M R Y
  have j := divide Y N
  have w := divide M N
  have c : size (Y ⊓ N) ≤ size (M ⊓ N) + size (J \ M) := by
    have d := triangle (Y ⊓ N) R M
    have e : (Y ⊓ N) ⊓ M ≤ M ⊓ N := le_inf inf_le_right (inf_le_left.trans inf_le_right)
    have h := mono e
    have l := divide (Y ⊓ N) M
    rw [covered (inf_le_left.trans t)] at d
    omega
  exact ⟨Y,v,k,by omega,by omega,by omega⟩

end
end FourColor.Augment.Local.Escort
