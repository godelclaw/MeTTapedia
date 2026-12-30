import MettapediaFourColor.LocalPortSpinOrbit

/-!
# Four pictures and a fifth given by rotation
-/
namespace FourColor.Augment.Local.Port.Vertex.Spin
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Cube Loom

/-- One hexadecimal digit per site, in order from the left. The four
rows describe the fields just before the four respective switches. -/
def panel : Fin 4 → ℕ :=
  ![0x0020132301230201102320101313230031213032121013203021203032321132130132120103203023203032320,
    0x0120132301230210012320101313231131213032120103203021203032320132130132120103203023203032320,
    0x0120232301230120012320102323131131213031210203203021203031320132130132120103203023203032320,
    0x0130233201230120013230102323131121313031210302302021203021230123130132130102302023203023230]

def repeatPanel : Fin 4 → ℕ :=
  ![0x132130132120103203023203032320,
    0x132130132120103203023203032320,
    0x132130132120103203023203032320,
    0x123130132130102302023203023230]

def readDigit (x i : ℕ) : Ink := Port.Dual.Crown.ink ((x >>> (4 * i)) % 16)
def face (j : Fin 4) (x : Base) : Ink := readDigit (panel j) (90 - x.val)
def segment (j : Fin 4) (x : Cellar) : Ink := readDigit (repeatPanel j) (29 - x.val)
def capInk : Ink := Port.Dual.Crown.ink 1
def bandColour (j : Fin 4) := mount (face j ∘ baseEnd) (segment j)

def before {n : ℕ} (j : Fin 4) : Point n → Ink := field (face j) (segment j) capInk

def nextFace (j : Fin 4) := if j = 3 then face 0 ∘ spinA else face (j+1)
def nextSegment (j : Fin 4) := if j = 3 then segment 0 ∘ spinB else segment (j+1)
def after {n : ℕ} (j : Fin 4) : Point n → Ink := field (nextFace j) (nextSegment j) capInk

theorem joined : ∀ j, Linked (face j) (segment j) := by
  unfold Linked
  decide +kernel

theorem seam_colour {n : ℕ} (j : Fin 4) (k : Fin (n + 1)) (x : Seam) :
    before j (seam k x) = face j (baseEnd x) := (joined j).see _ _

theorem before_band {n : ℕ} (j : Fin 4) (k : Fin n) :
    before j ∘ window k = bandColour j := (joined j).span k

theorem next_joined : ∀ j, Linked (nextFace j) (nextSegment j) := by
  unfold Linked
  decide +kernel

theorem next_zero {n : ℕ} :
    (after 3 : Point n → Ink) = before 0 ∘ spin n := by
  funext p
  rcases p with _|x
  · rfl
  rcases x with i|⟨j,i⟩ <;> rfl

theorem complete {n : ℕ} (j : Fin 4) : Full Rim (before (n := n) j) := by
  have t : ∀ u c, ∃ i, face u (lip i) = c := by decide +kernel
  intro c
  obtain ⟨i,e⟩ := t j c
  exact ⟨_,⟨i,rfl⟩,e⟩

end
end FourColor.Augment.Local.Port.Vertex.Spin
