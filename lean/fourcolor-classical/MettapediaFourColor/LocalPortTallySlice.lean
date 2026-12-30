import MettapediaFourColor.LocalPortTallyParity

/-!
# The two signs in a fixed named boundary fibre
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x i j : W} {p q : W → Ink}
  {a b c d e : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)}

variable [Fintype W]


variable {f t : Ink} {n : ℕ} {C : Set W}

def rows (S : Finset (W → Ink)) (x : W) (z : Fin 5 → W) (a b c d t : Ink) :=
  S.filter (fun p => p x = t ∧ Readout p z a b c d)

def slice (G : SimpleGraph W) (x : W) (S : Finset (W → Ink)) (z : Fin 5 → W)
    (a b c d t : Ink) (n : ℕ) :=
  (rows S x z a b c d t).filter fun p => sign G x p a = n

omit [Fintype W] in
theorem mem_rows : p ∈ rows S x z a b c d t ↔ p ∈ S ∧ p x = t ∧ Readout p z a b c d :=
  Finset.mem_filter

theorem mem_slice : p ∈ slice G x S z a b c d t n ↔
    p ∈ S ∧ p x = t ∧ Readout p z a b c d ∧ sign G x p a = n := by
  simp only [slice,Finset.mem_filter,mem_rows,and_assoc]

theorem fixed_x (u : C ∈ pieces G (sites x p e f)) : trade p e f C x = p x := by
  exact ite_eq_right (fun v => (locate u v).1.1 rfl)

omit [Fintype W] in
theorem no_ports (r : Ring G x z) (m : Readout p z a b c d) (off : ¬ near G x C) :
    Readout (trade p e f C) z a b c d := by
  have eq : trade p e f C ∘ z = p ∘ z := by
    funext j
    exact ite_eq_right (fun h => off ⟨_,h,r.center j⟩)
  rw [readout,eq,← readout]
  exact m

theorem same_sign (m : Names a b c d)
    (u : Pattern G x p a b c d) (v : Pattern G x (trade p e f C) a b c d) :
    sign G x (trade p e f C) a = sign G x p a := by
  by_cases first : a ≠ e ∧ a ≠ f
  · exact saved first.1 first.2
  by_cases second : b ≠ e ∧ b ≠ f
  · rw [← v.gap,← u.gap,saved second.1 second.2]
  have third : c ≠ e ∧ c ≠ f := by
    have ac := m.ac
    have bc := m.bc
    have ab := m.ab
    grind
  have h := v.left
  rw [saved third.1 third.2] at h
  exact Nat.add_left_cancel (h.trans u.left.symm)

variable [G.LocallyFinite] {R : Data G}

theorem internal (l : Law G R x z S) (hp : p ∈ slice G x S z a b c d t n)
    (off : C ∈ away G x (sites x p e f)) (ne : e ≠ f) :
    trade p e f C ∈ slice G x S z a b c d t n := by
  obtain ⟨h,i,m,k⟩ := mem_slice.mp hp
  obtain ⟨u,v⟩ := Finset.mem_filter.mp off
  have b := along l.closed h (trading (l.closed.good p h) u ne)
  have c := no_ports (e := e) (f := f) l.ring m v
  exact mem_slice.mpr ⟨b,(fixed_x u).trans i,c,
    (same_sign m.toNames (parity l h m) (parity l b c)).trans k⟩

end
end FourColor.Augment.Local.Port.Vertex.Tally
