import Mettapedia.Combinatorics.WitnessRigidity.BinaryLockObserve
import Mettapedia.Combinatorics.WitnessRigidity.PortLineExceptional

/-!
# One center for a whole menu of views with different multiplicities
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PortLine
open Finset CrossRead PrivateFaces Priced BinaryLock
open scoped Classical

noncomputable section

open scoped BigOperators

variable {X Y V K C L : Type*} [Fintype Y] [Fintype K] [Fintype C]
variable {R : Y → X → Y → Prop} {U : X → Prop} {l : ℕ}

def observed (R : Y → X → Y → Prop) (e : Y → V) (d : Y) (x : X) (v : V) :=
  ∃ y, R d x y ∧ e y = v

theorem cost {b r : ℕ} {d : Y} {x : X} {e : Y → V} {F : Finset V}
    (hb : Load e F b) (hr : Few (observed R e d x) F r) :
    (entries R (fun y => e y ∈ F) d x).card ≤ b*r := by
  let H := entries R (fun y => e y ∈ F) d x
  let T := F.filter (observed R e d x)
  have he : Set.MapsTo e H T := by
    intro y hy
    obtain ⟨hf,hh⟩ := mem_entries.mp hy
    exact mem_filter.mpr ⟨hf,y,hh,rfl⟩
  have hh (v) (hv : v ∈ T) : (H.filter (fun y => e y = v)).card ≤ b :=
    le_trans (card_le_card (filter_subset_filter _ (subset_univ _))) (hb v (mem_filter.mp hv).1)
  change H.card ≤ _
  rw [card_eq_sum_card_fiberwise he]
  exact (sum_le_sum hh).trans (by rw [sum_const,smul_eq_mul,mul_comm];exact Nat.mul_le_mul_left b hr.2)

variable [Fintype L] [Nonempty Y] {D : C → Type*} [∀ c, Fintype (D c)]
variable {ψ : ∀ c, (D c → L) → Equiv.Perm Y}

theorem menu (z : L) (hq : Fintype.card L = 256)
    (hi : ∀ c y, Function.Injective (fun w => ψ c w y))
    (hf : ∀ x, ¬ U x → ∃ c, Embeds R (ψ c) l x)
    (e : K → Y → V) (F : K → Finset V) (b r : K → ℕ)
    (he : ∀ j, Load (e j) (F j) (b j))
    (hk : Fintype.card C * (∑ j, b j * r j) < 2^l) :
    ∃ d, ∀ x j, Few (observed R (e j) d x) (F j) (r j) →
      ((∀ y, R d x y → y = d) → e j d ∈ F j) ∧ (e j d ∈ F j → U x) := by
  let B (c : C) (j : K) := exceptional R (ψ c) l (fun y => e j y ∈ F j) (b j * r j)
  obtain ⟨d,hd⟩ := cover (B := B) (a := fun j => b j * r j)
    (fun c j => one_chart _ _ _ _ z hq (hi c)) hk
  refine ⟨d,fun x j hj => ⟨fun hx => ?_,fun hm => ?_⟩⟩
  · obtain ⟨v,hv⟩ := hj.1
    obtain ⟨hv,y,hy,rfl⟩ := mem_filter.mp hv
    rwa [← hx _ hy]
  · by_contra hn
    obtain ⟨c,hc⟩ := hf x hn
    exact hd c j (mem_exceptional.mpr ⟨hm,x,hc,cost (he j) hj⟩)

end

end Mettapedia.Combinatorics.WitnessRigidity.PortLine
