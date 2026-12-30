import MettapediaFourColor.LocalPortBlinkCorners

/-!
# Adding three edge names modulo three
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

abbrev Trit := ZMod 3

def tint (a : Ink) : Trit :=
  if a = (0,1) then 1 else if a = (1,0) then 2 else 0

def dye (i : Trit) : Ink :=
  if i = 1 then (0,1) else if i = 2 then (1,0) else (1,1)

theorem bright : ∀ i, dye i ≠ 0 := by decide +kernel

def hue (p : W → Ink) (u v : W) := tint (p u + p v)

theorem hue_comm (p : W → Ink) (u v : W) : hue p u v = hue p v u := by
  unfold hue
  rw [add_comm]

def spin (p : W → Ink) (u v w : W) := hue p u v - hue p v w

def Uniform (p q r : W → Ink) (u v w : W) :=
  spin p u v w = spin q u v w ∧ spin q u v w = spin r u v w

def tri (p q r : W → Ink) (u v : W) := hue p u v + hue q u v + hue r u v

def Law (G : SimpleGraph W) (p q r : W → Ink) :=
  ∀ ⦃u v w⦄, G.Adj u v → G.Adj v w → G.Adj w u → ¬ Uniform p q r u v w

theorem same_three : ∀ a b c : Ink, a ≠ b → b ≠ c → c ≠ a →
    tint (a+b) + tint (b+c) + tint (c+a) = 0 ∧ tint (a+b) - tint (b+c) ≠ 0 :=
  by decide +kernel

theorem tri_eq : ∀ i j k : Trit, i ≠ 0 → j ≠ 0 → k ≠ 0 →
    (i + j + k = 0 ↔ i = j ∧ j = k) := by decide +kernel

theorem trace : ∀ i j k : Trit, i + j + k = 0 →
    (dye i + (dye j + dye k) = 0 ↔ i - j ≠ 0) := by decide +kernel

theorem balanced (hp : Vertex.Proper G p) (hq : Vertex.Proper G q) (hr : Vertex.Proper G r)
    (hu : G.Adj u v) (hv : G.Adj v w) (hw : G.Adj w u) :
    dye (tri p q r u v) + (dye (tri p q r v w) + dye (tri p q r w u)) = 0 ↔
      ¬ Uniform p q r u v w := by
  have h (t : W → Ink) (a : Vertex.Proper G t) :
      hue t u v + hue t v w + hue t w u = 0 ∧ spin t u v w ≠ 0 :=
    same_three _ _ _ (a hu) (a hv) (a hw)
  obtain ⟨p₀,p₁⟩ := h p hp
  obtain ⟨q₀,q₁⟩ := h q hq
  obtain ⟨r₀,r₁⟩ := h r hr
  have sum : tri p q r u v + tri p q r v w + tri p q r w u = 0 := by
    unfold tri
    calc
      _ = (hue p u v + hue p v w + hue p w u) + (hue q u v + hue q v w + hue q w u) +
            (hue r u v + hue r v w + hue r w u) := by ac_rfl
      _ = _ := by rw [p₀,q₀,r₀,add_zero,add_zero]
  have sub : tri p q r u v - tri p q r v w =
      spin p u v w + spin q u v w + spin r u v w := by unfold tri spin; abel
  rw [trace _ _ _ sum,sub,ne_eq,tri_eq _ _ _ p₁ q₁ r₁]
  rfl


end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
