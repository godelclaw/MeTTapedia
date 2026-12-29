import MettapediaFourColor.LocalPortFreezeRadius

/-!
# One sequence simultaneously minimizes peak size, radius and diameter
-/
namespace FourColor.Augment.Local.Port.Vertex.Freeze
open SimpleGraph Relation Equiv Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Circle
variable {I : Type} [Fintype I] [DecidableEq I] {c : Circle I} {h : ℕ}
open Node
local notation "V" => Node c h

theorem diameter_iff {i : I} (active : c.marked.Nonempty) (m : i ∉ c.marked) (r : ℕ) :
    (∃ p, Proper (c.mesh h) p ∧
      ReflTransGen (c.Diameter h r) (c.initial.paint h) p) ↔ h ≤ r := by
  constructor
  · rintro ⟨p,ok,steps⟩
    by_contra! less
    apply locked active m (c.keep h) _ ok
    exact ReflTransGen.mono (fun _ _ d => small_diameter d less) _ _ steps
  intro le
  obtain ⟨p,ok,hist⟩ := c.tight_repair h
  refine ⟨p,ok,ReflTransGen.mono ?_ _ _ hist⟩
  intro u v d
  exact ⟨d.2.2.1,fun x y a b => (d.2.2.2 x y a b).trans le⟩

theorem radius_iff {i : I} (active : c.marked.Nonempty) (m : i ∉ c.marked) (r : ℕ) :
    (∃ p, Proper (c.mesh h) p ∧
      ReflTransGen (c.Ball h r) (c.initial.paint h) p) ↔ (h + 1) / 2 ≤ r := by
  constructor
  · rintro ⟨p,ok,steps⟩
    have := lower_radius active m ok steps
    omega
  intro le
  obtain ⟨p,ok,hist⟩ := c.tight_repair h
  refine ⟨p,ok,ReflTransGen.mono ?_ _ _ hist⟩
  intro u v d
  obtain ⟨l,x,z⟩ := d.2.1
  exact ⟨l,x,fun i n => (z i n).trans le⟩

/-- The order grows linearly and the maximum degree stays at most
nine. Unlimited histories are allowed in both lower bounds. -/
theorem sharp (k : ℕ) (positive : 0 < k) :
    let a := specimen
    let G := a.mesh k
    let H := a.opened k
    let p := a.initial.paint k
    Fintype.card (Node a k) = 16 * (k + 1) + 4 ∧
    (∀ i, G.degree i ≤ 9) ∧
    (∃ x y, Challenge G (a.drawing k) H x y p k) ∧
    (∃ q, Proper G q ∧ ReflTransGen (a.Tight k) p q) ∧
    (∀ r, (∃ q, Proper G q ∧ ReflTransGen (a.Diameter k r) p q) ↔ k ≤ r) ∧
    (∀ r, (∃ q, Proper G q ∧ ReflTransGen (a.Ball k r) p q) ↔ (k + 1) / 2 ≤ r) := by
  have act : specimen.marked.Nonempty := ⟨0,by decide +kernel⟩
  have un : (1 : Fin 4) ∉ specimen.marked := by decide +kernel
  obtain ⟨n,d⟩ := unbounded k positive
  refine ⟨n,?_,d,tight_repair _ _,diameter_iff act un,radius_iff act un⟩
  intro i
  convert at_most_nine (c := specimen) (h := k) (by decide) i using 2

end Circle

end
end FourColor.Augment.Local.Port.Vertex.Freeze
