import MettapediaFourColor.LocalLadderGeometry
import MettapediaFourColor.LocalLadderLocked
import MettapediaFourColor.LocalLadderDye
import MettapediaFourColor.LocalDisjoint

/-! Any single ball fails from the specified start. Two small balls suffice. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

theorem distinct_inks (k : ℕ) :
    ∀ i j, (inkGraph k 0).Adj i j → ¬(inkGraph k 1).Adj i j := by
  rintro i _ ⟨a,rfl,s⟩ ⟨b,t,r⟩
  have : b = a := port_inj i t
  subst b
  exact (by decide : (0:T) ≠ 1) (s.symm.trans r)

theorem origin_rank (k : ℕ) : value (origin k) = 4 * (m k - 2) := by
  let f : Bool × Bool × X k → V k := Sum.inr ∘ Sum.inl
  have a : Function.Injective f := Sum.inr_injective.comp Sum.inl_injective
  have p : Finset.univ.filter (Free (start k)) = Finset.univ.image f := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    rcases x with ⟨t,j⟩|⟨b,q,i⟩|⟨b,q,y⟩
    · have h : ¬ Free (start k) (bar t j) := fun e => e _ ⟨rung _ _,rfl⟩
      exact iff_of_false h (by simp [f])
    · exact iff_of_true (free _ _ _) ⟨(b,q,i),rfl⟩
    have h : ¬ Free (start k) (tie b q y) := fun e => e _ ⟨crossbar _ _ _,rfl⟩
    exact iff_of_false h (by simp [f])
  change (Finset.univ.filter (Free (start k))).card = _
  rw [p,Finset.card_image_of_injective _ a,Finset.card_univ]
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  omega

theorem repair (k : ℕ) :
    0 < value (origin k) ∧
    (∀ v, Walk (Radius (graph k) k) (origin k) v → v.val.1 = start k) ∧
    (∀ s v, Buffered (Radius (graph k) k) s (origin k) v → 0 < value v) ∧
    ∃ z, value z = 0 ∧ Walk (Twin (graph k)) (origin k) z := by
  have g := geometry k
  have pos : 0 < value (origin k) := by rw [origin_rank]; have := wide k; omega
  refine ⟨pos,fun _ => locked (connected k),?_,?_⟩
  · intro s v w
    change 0 < rank v.val.1
    rw [locked (connected k) w.walk]
    exact pos
  obtain ⟨q,m,f⟩ := state_of_disjoint g (painted k 0) (painted k 1) (distinct_inks k)
  refine ⟨⟨(_,q),m⟩,?_,twin_connected g _ _⟩
  change rank (inkGraph k 0) = 0
  simp [rank,f]

end
end FourColor.Augment.Local.Ladder
