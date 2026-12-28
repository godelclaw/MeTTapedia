import Mettapedia.Combinatorics.WitnessRigidity.GapCoordinates
import Mettapedia.Combinatorics.WitnessRigidity.PrivateTranslate

/-!
# When every possible designated point is exposed beyond the decision gap
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
open Finset CrossRead RereadGap SkipLaw
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {G : I → I → Prop} {g : ℕ}
variable {L V K : Type*} [Fintype L]
variable {e : Labels G L → V} {F : K → Finset V}

def directions (G : I → I → Prop) (g : ℕ) :=
  (univ.filter (fun x => ¬ near G g x)).image (free G)

def Decodable (G : I → I → Prop) (g : ℕ) (e : Labels G L → V)
    (F : K → Finset V) (d : Labels G L) :=
  ∃ yes, Separates (fun x => Isolation.Success (fiber (restriction G L) e d x) F)
    yes (Legal G) (near G g)

omit [Fintype L] in
theorem exposed_free (x : Bits I) (k : K) (d : Labels G L) :
    exposed (forget L) e F (free G x) k d ↔ exposed (restriction G L) e F x k d := by
  simp only [exposed,free_eq]

omit [Fintype L] in
theorem fails_iff (he : Function.Injective e) :
    (∀ d, ¬ Decodable G g e F d) ↔ Exhausts (directions G g) e F := by
  have hp : ∃ x, Legal G x := ⟨fun _ => false,by simp [Legal]⟩
  have hw (d : Labels G L) : Decodable G g e F d ↔
      ∀ x, ¬ near G g x → ∀ k, ¬ exposed (restriction G L) e F x k d :=
    separates_fibers hp (fun _ hx => legal_injective _ hx) he
  constructor
  · intro hn d
    have hh := mt (hw d).mpr (hn d)
    push Not at hh
    obtain ⟨x,hx,k,hk⟩ := hh
    exact ⟨k,free G x,mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩,
      (exposed_free _ _ _).mpr hk⟩
  · intro h d hd
    obtain ⟨k,S,hs,hk⟩ := h d
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    exact (hw d).mp hd x (mem_filter.mp hx).2 k ((exposed_free _ _ _).mp hk)

theorem positive [Fintype K] (he : Function.Injective e) (b : Labels G L)
    (h : Fintype.card K * (basis (directions G g) b).card < Fintype.card (Labels G L)) :
    ∃ d, Decodable G g e F d := by
  by_contra! hn
  have hu := lower ((fails_iff he).mp hn) b
  simp only [Labels,Fintype.card_fun] at h hu
  exact h.not_ge hu

theorem negative [Nonempty L] (he : Function.Injective e) (b : Labels G L)
    {m l : ℕ} (hm : 0 < m)
    (hu : Fintype.card (Labels G L) ≤ m * (basis (directions G g) b).card)
    (hl : Fintype.card (Labels G L) ≤ 2^l) :
    ∃ F : Fin (m*((arcs G).card+1)*(l+1)) → Finset V, ∀ d, ¬ Decodable G g e F d := by
  simp only [Labels,Fintype.card_fun] at hu hl
  have hh := from_basis he b hm hu hl
  rw [Fintype.card_coe] at hh
  obtain ⟨F,hF⟩ := hh
  exact ⟨F,(fails_iff he).mpr hF⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
