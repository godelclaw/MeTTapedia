import MettapediaFourColor.HexLayerTie

/-!
# The initial equality on the seven-cycle
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexLayer
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open SimpleGraphDartRotation Region RimWord RingCut HexEar
variable {W : Type} {H : SimpleGraph W} {A B : Set W} {z y : Fin 6 → W} {v u : W}
  {ρ : Data H}

def seeds : List ℕ :=
  [1212132,1212312,1212342,1213132,1213142,1213212,1213232,
   1213242,1213412,1213432,1231212,1231232,1231242,1231312,
   1231342,1231412,1231432,1232132,1232142,1232312,1232342,
   1232412,1232432,1234132,1234142,1234212,1234232,1234242,
   1234312,1234342]

def row (n : ℕ) (i : Fin 7) : Ink := hue ((n / 10^(6-i.val)) % 10)

def fix (a b c d : Ink) : Word 7 := ![0,(1,0),a,b,c,d,(1,0)]

def code (a b c d : Ink) : ℕ :=
  let f := Equiv.swap (hue 3) (hue 4)
  if number a b c d * 10 + 2 ∈ seeds then number a b c d * 10 + 2
  else number (f a) (f b) (f c) (f d) * 10 + 2

set_option maxHeartbeats 1500000 in
-- Four free sites remain after the first edge and the equality.
theorem labels : ∀ a b c d : Ink, (1,0) ≠ a → a ≠ b → b ≠ c → c ≠ d → d ≠ (1,0) →
    code a b c d ∈ seeds ∧ Shape (fix a b c d) (row (code a b c d)) := by
  decide +kernel

theorem Strip.seed [Finite W] (s : Strip H A B z y)
    (r : Ribbon H A z) (t : Three H A z) (small : Supply H) (conn : H.Connected) :
    ∃ n ∈ seeds, RingCut.Visits (erase H (· ∈ base B z)) (seven z y) (row n) := by
  obtain ⟨p,h,u⟩ := s.tie small conn
  let w := p ∘ seven z y
  have out (i : Fin 7) : seven z y i ∉ base B z := by
    unfold seven
    split_ifs with k
    · exact s.base_near _
    · exact s.base_out _ ((show ∀ j, ¬ tip j → 3 ≤ (ix j).val by decide +kernel) i k)
  have legal (i) : w i ≠ w (i + 1) := h ⟨out i,out _,s.rim r t i⟩
  have eq : w 6 = w 1 := u.symm
  obtain ⟨f,l,g⟩ := HexBelt.pair (show w 0 ≠ w 1 from legal 0)
    (show (0 : Ink) ≠ (1,0) from by decide +kernel)
  have last : f (w 6) = (1,0) := (congrArg f eq).trans g
  have e (i) : f (w i) ≠ f (w (i + 1)) := f.injective.ne (legal i)
  have a : f ∘ w = fix (f (w 2)) (f (w 3)) (f (w 4)) (f (w 5)) := by
    funext j
    fin_cases j
    · exact l
    · exact g
    · rfl
    · rfl
    · rfl
    · rfl
    exact last
  obtain ⟨m,b⟩ := labels _ _ _ _ (g ▸ e 1) (e 2) (e 3) (e 4)
    (by have q : f (w 5) ≠ f (w 6) := e 5; rwa [last] at q)
  have v : RingCut.Visits (erase H (· ∈ base B z)) (seven z y) w := ⟨p,h,rfl⟩
  have d := v.rename f
  rw [a] at d
  exact ⟨_,m,d.shape b⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.HexLayer
