import MettapediaFourColor.LocalPortFloodSlots

/-!
# Reverse a deletion with a connected colour constraint
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

/-- The order at each centre is the original order, before any deletions. -/
def Disks (H : SimpleGraph W) :=
  ∀ x, ∃ (k : ℕ) (_nz : NeZero k) (z : Fin k → W) (J : SimpleGraph W),
    (∀ i, H.Adj x i → ∃ t, z t = i) ∧
    (∀ ⦃i j⦄, H.Adj i j → i ≠ x → j ≠ x → J.Adj i j) ∧ PlanarCuts J z

/-- S is a connected support in the original graph. Its live vertices
must receive a common colour. Dead vertices in S may mediate equality. -/
def Linked (H : SimpleGraph W) (S : Set W) :=
  ∀ p : W → Ink, (∀ ⦃i j⦄, H.Adj i j → i ∈ S → j ∈ S → p i = p j) →
    ∀ ⦃i j⦄, i ∈ S → j ∈ S → p i = p j

def Holds (H : SimpleGraph W) (S : Set W) (U : Finset W) (p : W → Ink) :=
  (∀ ⦃i j⦄, H.Adj i j → i ∈ U → j ∈ U → p i ≠ p j) ∧
  ∀ ⦃i j⦄, i ∈ S → j ∈ S → p i = p j

def Exits (H : SimpleGraph W) (S : Set W) (U : Finset W) (x : W) :=
  ∃ T : Finset W, T.card ≤ 4 ∧
    (∀ i ∈ T, H.Adj x i) ∧
    ∀ i ∈ U, H.Adj x i → i ∈ T ∨ (i ∈ S ∧ ∃ j ∈ T, j ∈ S)

variable {S : Set W} {U : Finset W} {x : W}

theorem restore [DecidableEq W] (pl : Disks H) (link : Linked H S) (off : x ∉ S)
    (ex : Exits H S U x) (ok : Holds H S (U.erase x) p) : ∃ q, Holds H S U q := by
  obtain ⟨k,inst,z,K,cov,away,cut⟩ := pl x
  obtain ⟨T,small,near,rep⟩ := ex
  obtain ⟨v,f,c,miss⟩ := spare cut p T small (fun i h => cov i (near i h))
  have ne {i : W} (s : i ∈ S) : i ≠ x := fun e => off (e ▸ s)
  have flat : ∀ ⦃i j⦄, i ∈ S → j ∈ S → v i = v j :=
    link v fun _ _ e l r => (f (away e (ne l) (ne r))).mpr (ok.2 l r)
  have absent (i) (m : i ∈ U) (e : H.Adj x i) : v i ≠ c := by
    rcases rep i m e with h|⟨a,j,t,b⟩
    · exact miss i h
    rw [flat a b]
    exact miss j t
  refine ⟨fun i => if i = x then c else v i,?_,?_⟩
  · intro i j e l r
    dsimp only
    split_ifs with a b b
    · exact (e.ne (a.trans b.symm)).elim
    · exact (absent j r (a ▸ e)).symm
    · exact absent i l (b ▸ e.symm)
    exact mt (f (away e a b)).mp (ok.1 e (Finset.mem_erase.mpr ⟨a,l⟩)
      (Finset.mem_erase.mpr ⟨b,r⟩))
  exact fun _ _ l r => by dsimp only; rw [ite_eq_right (ne l),ite_eq_right (ne r),flat l r]

end Flood

end
end FourColor.Augment.Local.Port.Height
