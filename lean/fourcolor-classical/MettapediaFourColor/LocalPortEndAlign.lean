import MettapediaFourColor.LocalPortEndRigid

/-!
# Aligning a colour at an attachment vertex

Use a single permutation on the entire piece. Its anchor may have
a colour outside the common list, in which case every internal name
already avoids that colour.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.EndPiece
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
local instance (V : Type) : DecidableEq V := Classical.typeDecidableEq V
variable {V : Type} {G : SimpleGraph V} {S T U C : Finset V}
  {L : V → Finset Ink} {x y z b : V} {c : Ink}

theorem align (K : Finset Ink) (k : Ink) (col : Allows G (insert b C) (fun _ => K)) :
    ∃ q : V → Ink, (∀ v ∈ C, q v ∈ K) ∧
      (∀ ⦃v w⦄, v ∈ C → w ∈ C → G.Adj v w → q v ≠ q w) ∧
      ∀ v ∈ C, G.Adj v b → q v ≠ k := by
  obtain ⟨p,m,e⟩ := col
  have hb : b ∈ insert b C := Finset.mem_insert_self _ _
  have mem (v) (mv : v ∈ C) : v ∈ insert b C := Finset.mem_insert.mpr (.inr mv)
  by_cases hk : k ∈ K
  · let π := Equiv.swap (p b) k
    refine ⟨fun v => π (p v),?_,fun _ _ i j a eq =>
      e (mem _ i) (mem _ j) a (π.injective eq),?_⟩
    · intro v hv
      have u : p b ∈ K := m b hb
      have t : p v ∈ K := m v (mem _ hv)
      simp only [π,Equiv.swap_apply_def]
      split_ifs <;> assumption
    intro v hv a eq
    exact e (mem _ hv) hb a (π.injective (eq.trans (Equiv.swap_apply_left _ _).symm))
  exact ⟨p,fun _ i => m _ (mem _ i),fun _ _ i j a => e (mem _ i) (mem _ j) a,
    fun _ i _ eq => hk (eq ▸ m _ (mem _ i))⟩

theorem cannot_align (ok : Enough G S L) (bad : Critical G S L) (p : Last G S C b)
    (hx : x ∈ C) : ¬ Allows G (insert b C) (fun _ => L x) := by
  intro col
  obtain ⟨f,mem,proper⟩ := bad.small (S \ C) Finset.sdiff_subset
    (fun eq => (Finset.mem_sdiff.mp (eq.symm ▸ p.inside hx : x ∈ S \ C)).2 hx)
  obtain ⟨q,m,e,t⟩ := align _ (f b) col
  refine bad.bad ⟨fun v => if v ∈ C then q v else f v,?_,?_⟩
  · intro v hv
    dsimp only
    split
    · rw [← same ok bad p hx ‹_›]
      exact m _ ‹_›
    exact mem _ (Finset.mem_sdiff.mpr ⟨hv,‹_›⟩)
  intro v w hv hw a
  dsimp only
  split_ifs with i j j
  · exact e i j a
  · have eq := (p.boundary i hw a).resolve_left j
    rw [eq] at a ⊢
    exact t _ i a
  · have eq := (p.boundary j hv a.symm).resolve_left i
    rw [eq] at a ⊢
    exact (t _ j a.symm).symm
  exact proper (Finset.mem_sdiff.mpr ⟨hv,i⟩) (Finset.mem_sdiff.mpr ⟨hw,j⟩) a

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.EndPiece
