import MettapediaFourColor.HexLayerLogic

/-!
# From supported words to a single pair of complete colourings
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

variable {K : SimpleGraph W} {u7 : Fin 7 → W}

def offered (H : SimpleGraph W) (u : Fin 7 → W) (n : ℕ) : Bool :=
  if RingCut.Visits H u (row n) then true else false

theorem read7 (n : ℕ) : offered H u7 n = true ↔ RingCut.Visits H u7 (row n) := by
  simp [offered]

theorem common (a : Regular (offers H z)) (b : Regular (offers K z))
    {h} (c : Expanded (offers H z) h) :
    ∃ n ∈ names, RingCut.Visits H z (HexEar.word n) ∧ RingCut.Visits K z (HexEar.word n) := by
  by_contra no
  refine consistent _ _ _ ⟨a,b,c,?_⟩
  intro n m
  rw [Bool.or_eq_true]
  by_cases k : offers H z n = true
  · have g : offers K z n ≠ true :=
      fun l => no ⟨n,m,(HexEar.read _).mp k,(HexEar.read _).mp l⟩
    exact .inr (by simpa using g)
  exact .inl (by simpa using k)

variable [Finite W]

theorem regular (s : Fence H A B z) (d : PlanarCuts (erase H (· ∈ B)) z)
    (a : Supplies (erase H (· ∈ B)) z) : Regular (offers (erase H (· ∈ B)) z) := by
  constructor
  · intro j m
    obtain ⟨n,k,t⟩ := a.reply s j m
    exact List.any_eq_true.mpr ⟨n,k,(HexEar.read _).mpr t⟩
  intro i m
  rw [Bool.or_eq_true]
  by_cases f : offers (erase H (· ∈ B)) z i.1 = true
  · obtain ⟨n,k,t⟩ := HexEar.answer d i (inside_good i m) ((HexEar.read _).mp f)
    exact .inr (List.any_eq_true.mpr ⟨n,k,(HexEar.read _).mpr t⟩)
  exact .inl (by simpa using f)

theorem Strip.expanded (s : Strip H A B z y) (r : Ribbon H A z) (t : Three H A z)
    (small : Supply H) (conn : H.Connected)
    (d : PlanarCuts (erase H (· ∈ base B z)) (seven z y)) :
    Expanded (offers (erase H (· ∈ B)) z)
      (offered (erase H (· ∈ base B z)) (seven z y)) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨n,k,f⟩ := s.seed r t small conn
    exact List.any_eq_true.mpr ⟨n,k,(read7 _).mpr f⟩
  · intro j m
    rw [Bool.or_eq_true]
    by_cases f : offered (erase H (· ∈ base B z)) (seven z y) j.1 = true
    · obtain ⟨n,k,u⟩ := return7 d j m ((read7 _).mp f)
      exact .inr (List.any_eq_true.mpr ⟨n,k,(read7 _).mpr u⟩)
    exact .inl (by simpa using f)
  intro j m
  rw [Bool.or_eq_true]
  by_cases f : offered (erase H (· ∈ base B z)) (seven z y) j.1 = true
  · exact .inr ((HexEar.read _).mpr (s.project t j m ((read7 _).mp f)))
  exact .inl (by simpa using f)

end
end FourColor.Augment.Local.Port.Dual.Moment.HexLayer
