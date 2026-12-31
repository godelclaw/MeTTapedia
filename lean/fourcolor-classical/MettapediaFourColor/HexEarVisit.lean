import MettapediaFourColor.HexEarAsk

/-!
# All contraction requests are made on the same six-site interface
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexEar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region RimWord RingCut
variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p : W → Ink} {w : Word 6}

variable {S : Set W} {B : N → Set W}

/-- Only the rim is shared with the retained graph. Its edges are
exactly the six consecutive pairs. -/
structure CapModel (H : SimpleGraph W) (S : Set W) (B : N → Set W)
    (z : Fin 6 → W) : Prop extends Region.Model H S B cap where
  sits : ∀ i, z i ∈ B (rim i)
  keep : ∀ i, z i ∈ S
  visible_rim : ∀ ⦃i v⦄, v ∈ S → v ∈ B i → ∃ j, rim j = i ∧ z j = v

theorem CapModel.safe (b : CapModel H S B z) {f : N → N} (e : clear f)
    {i j : N} {v u : W} (a : v ∈ S) (d : u ∈ S) (l : v ∈ B i) (g : u ∈ B j)
    (w : cap.Adj i j) : f i ≠ f j := by
  obtain ⟨i,rfl,_⟩ := b.visible_rim a l
  obtain ⟨j,rfl,_⟩ := b.visible_rim d g
  have t : ∀ i j, side (rim i) (rim j) → j = i+1 ∨ i = j+1 := by decide +kernel
  rcases t i j w with rfl|rfl
  · exact e i
  exact (e j).symm

/-- Each answer includes the entire compatible exterior colouring. -/
theorem CapModel.reply [Finite W] (b : CapModel H S B z)
    (small : Supply H) (conn : H.Connected)
    (r : Request) (m : soundRequest r) :
    ∃ n ∈ r.2, RingCut.Visits (erase H (· ∉ S)) z (word n) := by
  obtain ⟨mem,allowed⟩ := m
  obtain ⟨paths,e⟩ := connected_requests r.1 mem
  obtain ⟨p,u,hp,read,a⟩ := Region.Model.query b.toModel small conn
    (pieces paths) (fun _ _ _ _ => b.safe e)
  have link : p ∘ z = u ∘ rim := funext fun i => read (b.sits i)
  have legal : ∀ i, (u ∘ rim) i ≠ (u ∘ rim) (i + 1) :=
    fun i eq => e i ((a (rim_edge i)).mp eq)
  obtain ⟨n,k,σ,l⟩ := labelled legal
  have yes : RingCut.Visits (erase H (· ∉ S)) z (word n) := by
    rw [← l,← link]
    exact RingCut.Visits.rename ⟨p,hp,rfl⟩ σ
  have ok : OnPieces cap (group r.1) (σ ∘ u) :=
    fun _ _ g => σ.injective.eq_iff.trans (a g)
  have facts := check ok
  have eq : (σ ∘ u) ∘ rim = word n := l
  rw [eq] at facts
  refine ⟨n,?_,yes⟩
  exact (allowed n k).resolve_right (fun h => h _ facts.1 _ facts.2.1 _ facts.2.2)

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
