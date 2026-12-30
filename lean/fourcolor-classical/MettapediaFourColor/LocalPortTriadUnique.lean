import MettapediaFourColor.LocalPortTriadExtend

/-!
# Outside values force the ternary extension through a degree-five puncture
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Triad
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x u v w : W} {p q r : W → Ink} {z : Fin 5 → W}

variable {f g : W → W → Trit} {i j k : W}

theorem shift_field (h : Conserves G f) (a b : Trit) :
    Conserves G (fun u v => a * f u v + b) := by
  intro i j k u v w
  have t := (show ∀ x : Trit, x + x + x = 0 by decide +kernel) b
  calc
    _ = a * (f i j + f j k + f k i) + (b + b + b) := by ring
    _ = 0 := by rw [t,h u v w,mul_zero,add_zero]

/-- At odd valence the edge values outside the puncture force the spokes.
The five differences alternate in sign and the last sign must equal the first. -/
theorem unique_spokes (d : Ring G x z) (hf : Conserves G f) (hg : Conserves G g)
    (sf : ∀ i, f x i = f i x) (sg : ∀ i, g x i = g i x)
    (h : ∀ ⦃i j⦄, (holeAt G x).Adj i j → f i j = g i j) :
    ∀ ⦃i j⦄, G.Adj i j → f i j = g i j := by
  let a (l : Fin 5) := f x (z l) - g x (z l)
  have turn (l : Fin 5) : a (l+1) = -a l := by
    have e := d.center l
    have m := d.center (l+1)
    have r := d.rim l
    have p := hf e r m.symm
    have q := hg e r m.symm
    rw [← sf,h ⟨e.ne.symm,m.ne.symm,r⟩] at p
    rw [← sg] at q
    unfold a
    linear_combination p - q
  have forced (u) (e : G.Adj x u) : f x u = g x u := by
    obtain ⟨l,rfl⟩ := d.full _ e
    have s := turn (l+1+1+1+1)
    rw [show l+1+1+1+1+1 = l from (by fin_cases l <;> rfl),turn,turn,turn,turn] at s
    simp only [neg_neg] at s
    exact sub_eq_zero.mp ((show ∀ t : Trit, t = -t → t = 0 by decide +kernel) (a l) s)
  intro u v e
  by_cases hu : u = x
  · subst u; exact forced _ e
  by_cases hv : v = x
  · subst v; rw [← sf,← sg]; exact forced _ e.symm
  exact h ⟨hu,hv,e⟩

/-- The three pairs at one properly coloured triangle exhaust the nonzero
differences of the four colours. Relabelling preserves the partition into pairs. -/
theorem sum_names (e : Equiv.Perm Ink) {a b c d : Ink} (ab : a ≠ b) (cd : c ≠ d)
    (h : a + b = c + d) : e a + e b = e c + e d := by
  have fact : ∀ a b c d : Ink, a ≠ b → c ≠ d → (a + b = c + d ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) ∨ (a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d)) :=
    by decide +kernel
  rw [fact _ _ _ _ (e.injective.ne ab) (e.injective.ne cd)]
  simpa only [e.apply_eq_iff_eq,ne_eq] using (fact _ _ _ _ ab cd).mp h

def Respects (H : SimpleGraph W) (p : W → Ink) (f : W → W → Trit) :=
  ∀ ⦃i j k l⦄, H.Adj i j → H.Adj k l → p i + p j = p k + p l → f i j = f k l

theorem Respects.permute {H : SimpleGraph W} (prop : Vertex.Proper H p)
    (h : Respects H p f) (e : Equiv.Perm Ink) : Respects H (e ∘ p) f := by
  intro i j k l a b h'
  have r := sum_names e.symm (e.injective.ne (prop a)) (e.injective.ne (prop b)) h'
  exact h a b (by simpa only [Equiv.symm_apply_apply] using r)

theorem respected_hue {H : SimpleGraph W} (p : W → Ink) : Respects H p (hue p) :=
  fun _ _ _ _ _ _ h => congrArg tint h

end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
