import MettapediaFourColor.LocalPortCubeFace

/-!
# A parity test for four runs on a disk
-/
namespace FourColor.Augment.Local.Port.Vertex.Cube
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}

/-- An unordered transition between the two specified values. -/
def pass (a b x y : Ink) : F2 :=
  if x ≠ y ∧ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) then 1 else 0

def even (w : Word 6) (a b : Ink) :=
  pass a b (w 0) (w 1) + pass a b (w 1) (w 2) + pass a b (w 2) (w 3) +
    pass a b (w 3) (w 4) + pass a b (w 4) (w 5) + pass a b (w 5) (w 0) = 0

instance (w : Word 6) (a b : Ink) : Decidable (even w a b) := by unfold even; infer_instance

abbrev Rim (H : SimpleGraph W) (z : Fin 6 → W) :=
  ∀ i, H.Adj (z i) (z (i+1))

theorem parity (disk : Contour.Integrates H) (ring : Rim H z) (v : W → Ink)
    (rep : ∀ ⦃i j k⦄, H.Adj i j → H.Adj j k → H.Adj k i →
      v i = v j ∨ v j = v k ∨ v k = v i) (a b : Ink) : even (v ∘ z) a b := by
  have sm : ¬ Turns H v (fun _ => 0) := by
    rintro ⟨i,j,k,x,y,t,f,g,l⟩
    simp only [name,zero_add] at f g l
    have zero : ∀ c : Ink, c+c = 0 := by decide +kernel
    rcases rep x y t with h|h|h
    · exact f (h ▸ zero _)
    · exact g (h ▸ zero _)
    · exact l (h ▸ zero _)
  have comm (x y : Ink) : pass a b x y = pass a b y x := by
    unfold pass
    congr 1
    apply propext
    rw [ne_comm]
    tauto
  obtain ⟨f,e⟩ := read disk sm (pass a b) comm (fun i => by simp [pass])
  simp only [diff,add_zero] at e
  unfold even
  simp only [Function.comp_apply]
  have close : H.Adj (z 5) (z 0) := ring 5
  rw [← e (show H.Adj (z 0) (z 1) from ring 0),← e (show H.Adj (z 1) (z 2) from ring 1),
    ← e (show H.Adj (z 2) (z 3) from ring 2),← e (show H.Adj (z 3) (z 4) from ring 3),
    ← e (show H.Adj (z 4) (z 5) from ring 4),← e close]
  exact (show ∀ a b c d e f : F2, a+b+(b+c)+(c+d)+(d+e)+(e+f)+(f+a) = 0
    by decide +kernel) _ _ _ _ _ _

/-- A second bit constant on each run of the first cannot separate
both opposite pairs of runs. -/
theorem four_runs (disk : Contour.Integrates H) (ring : Rim H z) (a b : W → F2)
    (order : a ∘ z = ![0, 1, 1, 0, 1, 1])
    (carry : ∀ ⦃i j⦄, H.Adj i j → a i = a j → b i = b j) :
    b (z 0) = b (z 3) ∨ b (z 1) = b (z 4) := by
  let v (i) : Ink := (a i,b i)
  have agree {i j} (e : H.Adj i j) (f : a i = a j) : v i = v j := Prod.ext f (carry e f)
  have rep {i j k} (x : H.Adj i j) (y : H.Adj j k) (t : H.Adj k i) :
      v i = v j ∨ v j = v k ∨ v k = v i := by
    rcases (show ∀ a b c : F2, a = b ∨ b = c ∨ c = a by decide +kernel)
      (a i) (a j) (a k) with h|h|h
    · exact .inl (agree x h)
    · exact .inr (.inl (agree y h))
    · exact .inr (.inr (agree t h))
  have clear := parity disk ring v @rep (0,0) (1,0)
  have val (i) : a (z i) = (![0, 1, 1, 0, 1, 1] : Fin 6 → F2) i := congrFun order i
  have t := carry (show H.Adj (z 1) (z 2) from ring 1) (by rw [val,val]; rfl)
  have u := carry (show H.Adj (z 4) (z 5) from ring 4) (by rw [val,val]; rfl)
  have check : ∀ x y z w : F2, even ![(0,x),(1,y),(1,y),(0,z),(1,w),(1,w)] (0,0) (1,0) →
      x = z ∨ y = w := by decide +kernel
  apply check (b (z 0)) (b (z 1)) (b (z 3)) (b (z 4))
  convert clear using 1
  funext i
  simp only [v,Function.comp_apply,val]
  fin_cases i <;> simp [← t,← u]

end
end FourColor.Augment.Local.Port.Vertex.Cube
