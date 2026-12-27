import Mettapedia.Combinatorics.WitnessRigidity.LatticePackingModel

/-!
# A private outcome forces the dual extension

A residual cover with a hit on the least outcome already covers everything.
Two distinct such hits would contradict privacy at their join.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LatticePacking
open Finset
open scoped Classical

variable {X V M : Type*} [Lattice X]

noncomputable section

variable {s : Finset X} {d : X → Finset V} {c : Finset V} {u v : V} {a : X}

omit [Lattice X] in
theorem Irredundant.avoids (h : Irredundant (avoid s d u) d c) : u ∉ c := by
  intro hu
  obtain ⟨_,hx,he,_⟩ := h.essential u hu
  exact (mem_avoid.mp hx).2 he

theorem private_join (hs : Closed s) (hd : Compatible d)
    (ha : ∀ x ∈ s, a ≤ x) (hu : u ∈ d a) (hc : Irredundant (avoid s d u) d c)
    (hv : v ∈ c) (hva : v ∈ d a) {y : X} (hy : y ∈ s) (hvy : v ∉ d y) :
    ∃ w ∈ c, w ∈ d y ∧ w ∉ d a := by
  obtain ⟨x,hx,hvx,only⟩ := hc.essential v hv
  obtain ⟨hx,nx⟩ := mem_avoid.mp hx
  have hz : x ⊔ y ∈ avoid s d u :=
    mem_avoid.mpr ⟨hs.upper x hx y hy,fun h => nx (hd.interval (ha x hx) le_sup_left hu h)⟩
  obtain ⟨w,hw,hwz⟩ := hc.hits _ hz
  have hwx : w ∉ d x := by
    intro h
    obtain rfl := only w hw h
    exact hvy (hd.interval (ha y hy) le_sup_right hva hwz)
  exact ⟨w,hw,(mem_union.mp (hd.upper _ _ hwz)).resolve_left hwx,
    fun h => hwx (hd.interval (ha x hx) le_sup_left h hwz)⟩

theorem already_hit (hs : Closed s) (hd : Compatible d)
    (ha : ∀ x ∈ s, a ≤ x) (hu : u ∈ d a) (hc : Irredundant (avoid s d u) d c)
    (hv : v ∈ c) (hva : v ∈ d a) :
    Irredundant s d c ∧ ∀ w ∈ c, w ∈ d a → w = v := by
  constructor
  · constructor
    · intro y hy
      by_cases h : v ∈ d y
      · exact ⟨v,hv,h⟩
      obtain ⟨w,hw,hwy,_⟩ := private_join hs hd ha hu hc hv hva hy h
      exact ⟨w,hw,hwy⟩
    · intro w hw
      obtain ⟨x,hx,h⟩ := hc.essential w hw
      exact ⟨x,(mem_avoid.mp hx).1,h⟩
  · intro w hw hwa
    obtain ⟨y,hy,_,only⟩ := hc.essential w hw
    by_cases h : v ∈ d y
    · exact (only v hv h).symm
    obtain ⟨t,ht,hty,hta⟩ := private_join hs hd ha hu hc hv hva (mem_avoid.mp hy).1 h
    exact (hta ((only t ht hty).symm ▸ hwa)).elim

omit [Lattice X] in
theorem add_hit (ha : a ∈ s) (hu : u ∈ d a) (hc : Irredundant (avoid s d u) d c)
    (miss : ∀ v ∈ c, v ∉ d a) : Irredundant s d (insert u c) := by
  constructor
  · intro y hy
    by_cases h : u ∈ d y
    · exact ⟨u,mem_insert_self _ _,h⟩
    obtain ⟨w,hw,hwy⟩ := hc.hits y (mem_avoid.mpr ⟨hy,h⟩)
    exact ⟨w,mem_insert_of_mem hw,hwy⟩
  · intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact ⟨a,ha,hu,fun w hw hwa =>
        (mem_insert.mp hw).resolve_right (fun h => miss w h hwa)⟩
    · obtain ⟨y,hy,hvy,only⟩ := hc.essential v hv
      obtain ⟨hy,ny⟩ := mem_avoid.mp hy
      exact ⟨y,hy,hvy,fun w hw hwy =>
        only w ((mem_insert.mp hw).resolve_left (fun h => ny (h ▸ hwy))) hwy⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.LatticePacking
