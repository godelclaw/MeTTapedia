import Mettapedia.Combinatorics.WitnessRigidity.PortLineColors

/-!
# Eight bits per vertex suffice for a common decoder
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PortLine
open Finset CrossRead SkipLaw SkipTrace SkipEdge SkipLoad RereadGap BinaryLock FiniteCoupling
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I : Type} [Fintype I] {G : I → I → Prop} {x : Bits I}
variable {side : I → Bool} {paint : I × I → SkipHosts.Dye} {k : ℕ}

variable {A K V : Type} [Fintype A] [Fintype K]
variable {R : (I → Bits A) → Bits I → (I → Bits A) → Prop}

theorem Local.decode (hr : Local G R) (hg : Host G side paint k) (ha : Fintype.card A = 8)
    (e : K → (I → Bits A) → V) (F : K → Finset V) (b r : K → ℕ)
    (he : ∀ j, Load (e j) (F j) (b j))
    (hk : 40401 * (∑ j, b j * r j) < 2^level (Fintype.card I)) :
    ∃ d, Separates (fun x j => Few (observed R (e j) d x) (F j) (r j))
      (fun j => e j d ∈ F j) (Legal G) (Allowed G) := by
  let D (c) := ↥(palette G paint c)
  let ψ := fun c => @column I A (palette G paint c)
  have hc : Fintype.card (Bits A) = 256 := by
    rw [Fintype.card_fun,Fintype.card_bool,ha]; decide
  have hh : Fintype.card SkipHosts.Dye = 40401 := Fintype.card_fin _
  obtain ⟨d,hd⟩ := menu (U := Allowed G) (D := D) (ψ := ψ)
    (l := level (Fintype.card I)) (R := R) (fun _ => false) hc
    (fun c y => columns (hg.classes c) y) (fun _ hx => hr.rich hg hx)
    e F b r he (by rwa [hh])
  exact ⟨d,fun x j hj => ⟨fun hx => (hd x j hj).1 (fun u => hr.legal d x u hx),
    (hd x j hj).2⟩⟩

theorem Local.isolate (hr : Local G R) (hg : Host G side paint k) (ha : Fintype.card A = 8)
    (e : (I → Bits A) → V) (he : Function.Injective e) (F : K → Finset V)
    (hk : 40401 * Fintype.card K < 2^level (Fintype.card I)) :
    ∃ d, Separates (fun x => Isolation.Success (observed R e d x) F)
      (fun j => e d ∈ F j) (Legal G) (Allowed G) := by
  obtain ⟨d,hd⟩ := hr.decode hg ha (fun _ => e) F (fun _ => 1) (fun _ => 1)
    (fun _ => injective_load he _) (by simpa using hk)
  exact ⟨d,fun x j hj => hd x j (one.mpr hj)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PortLine
