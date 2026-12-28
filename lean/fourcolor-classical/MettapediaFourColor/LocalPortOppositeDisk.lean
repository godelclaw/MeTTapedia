import MettapediaFourColor.LocalPortOppositeFrame

/-!
# The boundary of a seven and three consecutive fives

Splice three consecutive sectors of the hub into the old seven-site
boundary in place of its two sectors incident with the hub. The
resulting eight sites are distinct. All surviving sectors occur once.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Opposite
open SimpleGraph Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
variable {W : Type} {G : SimpleGraph W} {R : Data G} {h : W} {J Y : Fin 7 → W}
  (b : Triple.Rows R h J Y) (r : RimAt R h (spokes J))
local notation "z" => rim J Y
local notation "I" => core h J

include b

theorem distinct : Function.Injective z := by
  have far' (i j) : Y i ≠ J j := fun e => b.wheel.outer i (.inr (e.symm ▸ b.wheel.spoke j))
  have away (i j) : J j ≠ Y i := (far' i j).symm
  have check (i j : Fin 8) : z i = z j → i = j := by
    fin_cases i <;> fin_cases j <;> simp [rim,far',away,b.wheel.seams.eq_iff,b.wheel.petals.eq_iff]
  exact fun {i j} => check i j

theorem star (i : W) (v : I i) : i = h ∨ G.Adj h i := by
  rcases v with (rfl|rfl|rfl)|rfl
  exacts [.inr (b.wheel.spoke 2),.inr (b.wheel.spoke 1),.inr (b.wheel.spoke 0),.inl rfl]

include r

theorem sectors (i : Fin 8) : ∃ t, I t ∧ Corner R t (z (i+1)) (z i) := by
  have old (j : Fin 7) :
      ∃ t, I t ∧ Corner R t (Triple.sites h J Y (j+1)) (Triple.sites h J Y j) := by
    obtain ⟨t,a,c⟩ := b.sectors j
    exact ⟨t,.inl a,c⟩
  have middle (j : Fin 7) : ∃ t, I t ∧ Corner R t (spokes J (j+1)) (spokes J j) :=
    ⟨h,.inr rfl,r.order j⟩
  fin_cases i
  exacts [old 2,old 3,old 4,old 5,middle 1,middle 2,middle 3,old 1]

theorem account (v a t : W) (mem : I v) (off : ¬ I a) (out : ¬ I t)
    (c : Corner R v t a) : ∃ i, z i = a ∧ z (i+1) = t := by
  rcases mem with m|rfl
  · obtain ⟨i,l,q⟩ := b.account v a t m (fun e => off (.inl e)) (fun e => out (.inl e)) c
    fin_cases i
    exacts [(off (.inr l.symm)).elim,⟨7,l,q⟩,⟨0,l,q⟩,⟨1,l,q⟩,⟨2,l,q⟩,
      ⟨3,l,q⟩,(out (.inr q.symm)).elim]
  obtain ⟨i,l,q⟩ := r.account c
  fin_cases i
  exacts [(off (.inl (.inr (.inr l.symm)))).elim,⟨4,l,q⟩,⟨5,l,q⟩,⟨6,l,q⟩,
    (out (.inl (.inl q.symm))).elim,(off (.inl (.inl l.symm))).elim,
    (off (.inl (.inr (.inl l.symm)))).elim]

end
end FourColor.Augment.Local.Port.Dual.Moment.Opposite
