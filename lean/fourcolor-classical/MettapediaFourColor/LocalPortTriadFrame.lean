import MettapediaFourColor.LocalPortTriadUnique

/-!
# An exterior triangle fixes a frame for every ternary extension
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

variable {f : W → W → Trit} {i j k : W}

theorem triangle_frame (prop : Vertex.Proper G p) (h : Respects G p f) (s : Conserves G f)
    (ij : G.Adj i j) (jk : G.Adj j k) (ki : G.Adj k i) :
    ∃ a b, ∀ ⦃u v⦄, G.Adj u v → f u v = a * hue p u v + b := by
  have interp : ∀ l m n : Ink, l ≠ m → m ≠ n → n ≠ l →
      ∀ r t z : Trit, r + t + z = 0 →
      ∃ a b, r = a * tint (l + m) + b ∧ t = a * tint (m + n) + b ∧
        z = a * tint (n + l) + b := by decide +kernel
  obtain ⟨a,b,c,d,e⟩ := interp _ _ _ (prop ij) (prop jk) (prop ki) _ _ _ (s ij jk ki)
  refine ⟨a,b,?_⟩
  intro u v uv
  have cover : ∀ l m n p q : Ink, l ≠ m → m ≠ n → n ≠ l → p ≠ q →
      p + q = l + m ∨ p + q = m + n ∨ p + q = n + l := by decide +kernel
  unfold hue
  rcases cover _ _ _ _ _ (prop ij) (prop jk) (prop ki) (prop uv) with r|r|r
  · rw [h uv ij r,r]; exact c
  · rw [h uv jk r,r]; exact d
  · rw [h uv ki r,r]; exact e

/-- It suffices to retain the equality pattern of the three exterior edge labels.
Even allowing a collapse of labels, all conserving extensions are affine copies. -/
theorem affine_extension (d : Ring G x z) (cyc : Blink.Cyclic G z) {t : Fin 5}
    (m : Input G x z t p) (h : Respects (holeAt G x) p f)
    (s : Conserves G f) (sym : ∀ i, f x i = f i x)
    (ij : (holeAt G x).Adj i j) (jk : (holeAt G x).Adj j k) (ki : (holeAt G x).Adj k i) :
    ∃ a b, ∀ ⦃u v⦄, G.Adj u v → f u v = a * extend x p u v + b := by
  have rest : Conserves (holeAt G x) f :=
    fun _ _ _ l n o => s l.2.2 n.2.2 o.2.2
  obtain ⟨a,b,e⟩ := triangle_frame m.outer h rest ij jk ki
  refine ⟨a,b,unique_spokes d s (shift_field (m.sums d cyc) a b) sym ?_ ?_⟩
  · intro l
    rw [mirrored x p x l]
  intro u v r
  simpa only [extend,ite_eq_right r.1,ite_eq_right r.2.1] using e r

end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
